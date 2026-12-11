#!/usr/bin/env python3
"""lean_gate: check that Lean proof files prove exactly their frozen statements, with standard axioms.

Standard library only. Run from (or point --project at) a Lake project whose dependencies are built;
nothing is built there and nothing is written there except the requested reports.

    # one or more nodes, by pattern ({n} is the node name)
    lean-gate --project . \\
        --proof-pattern 'work/Proof_{n}.lean' \\
        --stmt-pattern  'stmts/Stmt_{n}.lean' \\
        --decl-pattern  'MyLib.{n}' \\
        --allow-import Mathlib --allow-import MyLib \\
        --lean-option autoImplicit=false -j 2 --jsonl out.jsonl  node1 node2 ...
    # a single pair of files
    lean-gate --project . --proof P.lean --stmt S.lean --decl MyLib.name

    # proofs that name their theorem `solution` while the frozen statement names it `MyLib.<node>`
        --decl-pattern solution --stmt-decl-pattern 'MyLib.{n}'

    # statements of other nodes, imported as sorried stubs, are leaves of the axiom walk
        --stub-module-prefix MyLib.Stubs.

Per node, in this order (the first failure is the status; --all-checks runs every layer anyway):

  1. FORBIDDEN_TOKEN      text pre-filter on the proof with comments and strings removed (sorry, admit,
                          native_decide, axiom, unsafe, extern, implemented_by, csimp, debug./skipKernelTC,
                          metaprogramming commands, `import Lean`, ...). A fast pre-check only.
  2. STATEMENT_TEXT_DIFF  the theorem header up to its top-level `:=`, whitespace-collapsed, in the proof
                          and the statement file. Secondary check only.
  3. COMPILE_ERROR        the proof is copied into a fresh temporary directory outside the project and
                          compiled there with the project's toolchain (`$LEAN_SYSROOT/bin/lean`) and
                          LEAN_PATH (captured once from `lake env`), a scrubbed environment and a sandbox:
                          `sandbox-exec` on macOS, `bwrap` on Linux (no network, no writes outside the
                          temporary directory, no reads under $HOME except the toolchain and LEAN_PATH;
                          on macOS also no credentials.json/.env). With --sandbox auto and no sandbox
                          available the gate still runs and says `sandbox off` in its summary and JSON.
                          Success = exit status 0 and no message of severity error (`lean --json`).
     NO_AXIOM_REPORT      `#print axioms <decl>` is appended to the copy; its report must be present.
  4. KERNEL_REJECTED      a trusted checker (`lean --run`, below) reads the compiled .olean as data and
                          replays every declaration through the kernel on top of the trusted imports.
  5. NOT_A_THEOREM        <decl> must be a theorem declared by the proof file itself.
     TYPE_MISMATCH        the statement file is elaborated on its own imports and the type of <decl> is
                          compared term for term (Expr.equal: binder names and annotations included) with
                          the replayed one; constants either file declares itself are compared too.
  6. BAD_AXIOMS           axioms of <decl>'s own closure (walked over the replayed declarations; theorems
                          imported from a stub module are leaves, reported as stub_deps) must lie in
                          {propext, Classical.choice, Quot.sound}; the proof may not declare any axiom.
                          With --no-stubs the full closure must. sorryAx and Lean.ofReduceBool fail.
     BAD_IMPORT           imports outside --allow-import, or constants from outside the import closure.
     AXIOM_REPORT_MISMATCH  the parsed `#print axioms` list differs from the checker's full closure.
  7. WARNINGS             only with --wfail.

Output: one human line per node on stdout, then a summary line (and a dependency-closure line when
stub dependencies were seen); machine-readable JSON per node with --json-dir and/or --jsonl.
Exit status 0 iff every node is OK (and, for several nodes, no gated dependency failed and no cycle).
"""
import argparse
import concurrent.futures as cf
import hashlib
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time
from pathlib import Path

try:
    from . import __version__ as GATE_VERSION
except ImportError:          # run as a single file
    GATE_VERSION = 'standalone'
STANDARD_AXIOMS = ('propext', 'Classical.choice', 'Quot.sound')
MODULE = 'LeanGate_Target'           # module name given to every compiled proof (and statement)

# (label, regex) applied to the proof with comments and string literals blanked out.
FORBIDDEN = [
    ('sorry', r'\bsorry\b'),
    ('admit', r'\badmit\b'),
    ('native_decide', r'\bnative_decide\b'),
    ('decide +native', r'\bdecide\s*\+\s*native\b|\bnative\s*:=\s*true\b'),
    ('ofReduceBool/ofReduceNat', r'\bofReduce(?:Bool|Nat)\b'),
    ('trustCompiler', r'\btrustCompiler\b'),
    ('axiom', r'\baxiom\b'),
    ('skipKernelTC', r'skipKernelTC'),
    ('set_option debug.*', r'\bdebug\.'),
    ('implemented_by', r'\bimplemented_by\b'),
    ('extern', r'\bextern\b'),
    ('unsafe', r'\bunsafe\b'),
    ('csimp', r'\bcsimp\b'),
    ('partial def', r'\bpartial\s+def\b'),
    ('metaprogramming command', r'(?m)^[ \t]*(?:@\[[^\]\n]*\][ \t]*)?(?:(?:private|protected|local|scoped|noncomputable)[ \t]+)*'
                                r'(?:elab|elab_rules|macro|macro_rules|syntax|declare_syntax_cat|initialize|'
                                r'builtin_initialize|simproc|dsimproc|add_decl_doc)\b'),
    ('run_cmd/run_tac/run_elab/run_meta', r'\b(?:run_cmd|run_tac|run_elab|run_meta)\b'),
    ('#eval/#exit', r'#(?:eval|exit|reduce)\b'),
    ('import Lean', r'(?m)^[ \t]*import[ \t]+Lean\b'),
]


def strip_comments_and_strings(text):
    """Blank out comments (nested /- -/, --) and string/char literals, keeping newlines."""
    out, i, n = [], 0, len(text)
    ident = re.compile(r"[\w'.!?₀-₉ₐ-ₜᵢ-ᵪⱼ]")
    while i < n:
        c = text[i]
        if text.startswith('/-', i):
            depth, j = 1, i + 2
            while j < n and depth:
                if text.startswith('/-', j):
                    depth, j = depth + 1, j + 2
                elif text.startswith('-/', j):
                    depth, j = depth - 1, j + 2
                else:
                    j += 1
            out.append(re.sub(r'[^\n]', ' ', text[i:j])); i = j
        elif text.startswith('--', i):
            j = text.find('\n', i)
            j = n if j < 0 else j
            out.append(' ' * (j - i)); i = j
        elif c == '"' or (c == 'r' and re.match(r'r#*"', text[i:]) and (i == 0 or not ident.match(text[i - 1]))):
            if c == 'r':
                hashes = re.match(r'r(#*)"', text[i:]).group(1)
                end = text.find('"' + hashes, i + 2 + len(hashes))
                j = n if end < 0 else end + 1 + len(hashes)
            else:
                j = i + 1
                while j < n and text[j] != '"':
                    j += 2 if text[j] == '\\' else 1
                j = min(n, j + 1)
            out.append(re.sub(r'[^\n]', ' ', text[i:j])); i = j
        elif c == "'" and (i == 0 or not ident.match(text[i - 1])):
            m = re.match(r"'(?:\\(?:u\{[0-9a-fA-F]+\}|x[0-9a-fA-F]{2}|.)|[^'\\\n])'", text[i:])
            if m:
                out.append(' ' * len(m.group(0))); i += len(m.group(0))
            else:
                out.append(c); i += 1
        else:
            out.append(c); i += 1
    return ''.join(out)


def scan_tokens(text):
    clean = strip_comments_and_strings(text)
    hits = []
    for label, rx in FORBIDDEN:
        for m in re.finditer(rx, clean):
            hits.append(f"{label} (line {clean.count(chr(10), 0, m.start()) + 1})")
    return hits


def text_signature(text, short):
    """What follows `theorem <short>` up to its first top-level `:=`, comments removed, whitespace collapsed
    (the name itself is left out, so a proof's `solution` can match a statement's `Ns.node`)."""
    clean = strip_comments_and_strings(text)
    m = re.search(r'(?m)^[ \t]*(?:@\[[^\]\n]*\][ \t]*)?(?:(?:private|protected|nonrec)[ \t]+)*'
                  r'(?:theorem|lemma)[ \t]+(?:[\w.]+\.)?' + re.escape(short) + r'(?![\w.\'])', clean)
    if not m:
        return None
    depth, j = 0, m.end()
    while j < len(clean):
        ch = clean[j]
        if ch in '([{⦃⟨':
            depth += 1
        elif ch in ')]}⦄⟩':
            depth -= 1
        elif depth == 0 and clean.startswith(':=', j):
            return ' '.join(clean[m.end():j].split())
        j += 1
    return None


def sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def import_allowed(mod, prefixes):
    return any(mod == p or mod.startswith(p + '.') or (p.endswith(('_', '.')) and mod.startswith(p))
               for p in prefixes)


class Toolchain:
    """The project's toolchain and LEAN_PATH, captured once from `lake env`."""

    def __init__(self, project):
        self.project = Path(project).resolve()
        r = subprocess.run(['lake', 'env', 'sh', '-c', 'printf "%s\\n%s\\n" "$LEAN_SYSROOT" "$LEAN_PATH"'],
                           cwd=self.project, capture_output=True, text=True, timeout=600)
        lines = r.stdout.split('\n')
        if r.returncode != 0 or len(lines) < 2 or not lines[0] or not lines[1]:
            raise SystemExit(f'lean_gate: `lake env` failed in {self.project} (exit {r.returncode}): '
                             f'{(r.stderr or r.stdout).strip()[:500]}')
        self.sysroot = os.path.realpath(lines[0])
        self.lean_path = lines[1]
        self.lean = os.path.join(self.sysroot, 'bin', 'lean')
        v = subprocess.run([self.lean, '--version'], capture_output=True, text=True, timeout=120)
        self.version = v.stdout.strip()
        m = re.search(r'version ([^,\s]+)', self.version)
        self.short_version = m.group(1) if m else self.version
        self.mathlib_rev = None
        manifest = self.project / 'lake-manifest.json'
        if manifest.exists():
            try:
                for p in json.loads(manifest.read_text()).get('packages', []):
                    if p.get('name') == 'mathlib':
                        self.mathlib_rev = p.get('rev')
            except (ValueError, OSError):
                pass


def sandbox_profile(work, tc):
    q = lambda p: '"' + p.replace('\\', '\\\\').replace('"', '\\"') + '"'
    home = os.path.realpath(os.path.expanduser('~'))
    reads = [tc.sysroot, work] + [os.path.realpath(p) for p in tc.lean_path.split(':') if p]
    return '\n'.join([
        '(version 1)',
        '(allow default)',
        '(deny network*)',
        '(deny file-write*)',
        f'(allow file-write* (subpath {q(work)}) (literal "/dev/null") (regex #"^/dev/tty") (regex #"^/dev/fd/"))',
        f'(deny file-read-data (subpath {q(home)}))',
        '(allow file-read-data ' + ' '.join(f'(subpath {q(p)})' for p in reads) + ')',
        '(deny file-read-data (regex #"/credentials\\.json$") (regex #"/\\.env$"))',
        '(deny process-exec*)',
        f'(allow process-exec* (literal {q(tc.lean)}))',
        '',
    ])


def bwrap_args(work, tc):
    """bubblewrap (Linux): the whole file system read-only, $HOME and /tmp replaced by empty
    directories, the toolchain and LEAN_PATH bound back read-only, the work directory writable,
    every namespace unshared (so no network)."""
    home = os.path.realpath(os.path.expanduser('~'))
    args = ['bwrap', '--die-with-parent', '--new-session', '--unshare-all',
            '--ro-bind', '/', '/', '--dev', '/dev', '--proc', '/proc', '--tmpfs', '/tmp']
    if home not in ('/', '/tmp'):
        args += ['--tmpfs', home]
    binds = [tc.sysroot] + [os.path.realpath(p) for p in tc.lean_path.split(':') if p]
    for b in dict.fromkeys(binds):
        if os.path.exists(b):
            args += ['--ro-bind', b, b]
    args += ['--bind', work, work, '--chdir', work, '--']
    return args


def bwrap_works():
    """True if bubblewrap is installed and may create namespaces here (Ubuntu 24.04 needs
    `sysctl kernel.apparmor_restrict_unprivileged_userns=0`)."""
    if not shutil.which('bwrap'):
        return False
    try:
        r = subprocess.run(['bwrap', '--ro-bind', '/', '/', '--unshare-all', '--', '/bin/true'],
                           capture_output=True, timeout=60)
        return r.returncode == 0
    except (OSError, subprocess.TimeoutExpired):
        return False


def choose_sandbox(mode):
    """'sandbox-exec', 'bwrap' or 'none'. `on` fails when neither is usable."""
    if mode == 'off':
        return 'none'
    if sys.platform == 'darwin' and os.path.exists('/usr/bin/sandbox-exec'):
        return 'sandbox-exec'
    if sys.platform.startswith('linux') and bwrap_works():
        return 'bwrap'
    if mode == 'on':
        raise SystemExit('lean_gate: --sandbox on, but neither sandbox-exec (macOS) nor a working bwrap '
                         '(Linux) is available')
    return 'none'


class Runner:
    def __init__(self, tc, work, sandbox):
        self.tc, self.work, self.sandbox = tc, work, sandbox
        self.profile = None
        if sandbox == 'sandbox-exec':
            self.profile = os.path.join(work, 'sandbox.sb')
            Path(self.profile).write_text(sandbox_profile(work, tc))

    def run(self, args, cwd, timeout):
        env = {'PATH': '/usr/bin:/bin', 'HOME': self.work, 'TMPDIR': self.work, 'LANG': 'en_US.UTF-8',
               'LEAN_PATH': self.tc.lean_path, 'LEAN_SYSROOT': self.tc.sysroot}
        cmd = [self.tc.lean, *args]
        if self.sandbox == 'sandbox-exec':
            cmd = ['/usr/bin/sandbox-exec', '-f', self.profile, *cmd]
        elif self.sandbox == 'bwrap':
            b = bwrap_args(self.work, self.tc)
            b[b.index('--chdir') + 1] = cwd
            cmd = b + cmd
        t = time.time()
        p = subprocess.Popen(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                             text=True, start_new_session=True)
        try:
            out, err = p.communicate(timeout=timeout)
            return p.returncode, out, err, time.time() - t, False
        except subprocess.TimeoutExpired:
            try:
                os.killpg(p.pid, signal.SIGKILL)
            except OSError:
                pass
            out, err = p.communicate()
            return None, out, err, time.time() - t, True


AXIOM_RX = re.compile(r"'(?P<decl>[^']+)' (?:depends on axioms: \[(?P<axs>[^\]]*)\]|does not depend on any axioms)")


def compile_proof(runner, job, lean_opts, timeout):
    """Compile the proof copy in its own directory; returns the compile record."""
    d = Path(runner.work) / job['id'] / 'proof'
    d.mkdir(parents=True)
    body = Path(job['proof']).read_text().rstrip('\n')
    src = f"{body}\n\n#print axioms {job['decl']}\n"
    report_line = body.count('\n') + 3
    (d / f'{MODULE}.lean').write_text(src)
    args = ['--json'] + [x for o in lean_opts for x in ('-D', o)] + ['-o', f'{MODULE}.olean', f'{MODULE}.lean']
    rc, out, err, secs, timed_out = runner.run(args, str(d), timeout)
    msgs, other = [], []
    for line in out.splitlines():
        try:
            m = json.loads(line)
            if isinstance(m, dict) and 'severity' in m:
                msgs.append(m); continue
        except ValueError:
            pass
        if line.strip():
            other.append(line)
    other += [l for l in err.splitlines() if l.strip()]
    errors = [m for m in msgs if m.get('severity') == 'error']
    warnings = [m for m in msgs if m.get('severity') == 'warning']
    printed = None
    for m in msgs:
        if m.get('severity') == 'information' and (m.get('pos') or {}).get('line') == report_line:
            mm = AXIOM_RX.search(' '.join(str(m.get('data', '')).split()))
            if mm and mm.group('decl') in (job['decl'], job['decl'].rsplit('.', 1)[-1]):
                printed = sorted(a.strip() for a in (mm.group('axs') or '').split(',') if a.strip())
    fmt = lambda m: f"{(m.get('pos') or {}).get('line', '?')}: {' '.join(str(m.get('data', '')).split())[:300]}"
    olean = d / f'{MODULE}.olean'
    return {'exit': rc, 'timed_out': timed_out, 'seconds': round(secs, 1),
            'errors': len(errors), 'warnings': len(warnings),
            'first_errors': [fmt(m) for m in errors[:5]], 'warning_texts': [fmt(m) for m in warnings[:10]],
            'other_output': other[:10], 'axioms_printed': printed,
            'olean': str(olean) if olean.exists() else None}


def run_checker(runner, jobs, stub_prefixes, lean_opts, timeout, npass=0):
    d = Path(runner.work) / f'_checker{npass}'
    d.mkdir()
    (d / 'LeanGateCheck.lean').write_text(CHECKER)
    lines = []
    for j in jobs:
        stmt = Path(runner.work) / j['id'] / 'Stmt.lean'
        if not stmt.exists():
            shutil.copyfile(j['stmt'], stmt)
        lines.append('\t'.join([j['id'], j['compile']['olean'], str(stmt), j['decl'], j['stmt_decl']]))
    (d / 'jobs.tsv').write_text('\n'.join(lines) + '\n')
    rc, out, err, secs, timed_out = runner.run(
        ['--run', 'LeanGateCheck.lean', 'jobs.tsv', ','.join(stub_prefixes) or '-', ','.join(lean_opts) or '-'],
        str(d), timeout)
    res = {}
    for line in out.splitlines():
        if line.startswith('LEAN_GATE_JSON '):
            try:
                r = json.loads(line[len('LEAN_GATE_JSON '):])
                res[r['id']] = r
            except (ValueError, KeyError):
                pass
    tail = (err.strip() or out.strip())[-1500:]
    return res, {'exit': rc, 'timed_out': timed_out, 'seconds': round(secs, 1),
                 'output_tail': tail if (rc != 0 or timed_out) else ''}


def decide(job, a):
    """Status and reasons, in the documented order."""
    reasons = []
    fail = lambda status, why: reasons.append((status, why))
    if job.get('missing'):
        return 'NO_FILE', [job['missing']]
    if job['tokens']:
        fail('FORBIDDEN_TOKEN', 'forbidden tokens: ' + '; '.join(job['tokens'][:8]))
    if job['text_match'] is False:
        fail('STATEMENT_TEXT_DIFF', 'theorem header differs from the statement file (text)')
    c = job.get('compile')
    chk = job.get('check')
    if c is not None:
        if c['timed_out']:
            fail('TIMEOUT', f"compile killed after {c['seconds']}s")
        elif c['exit'] != 0 or c['errors'] or not c['olean']:
            why = f"lean exit {c['exit']}, {c['errors']} error(s)"
            if c['first_errors']:
                why += ': ' + ' | '.join(c['first_errors'][:3])
            elif c['other_output']:
                why += ': ' + ' | '.join(c['other_output'][:3])
            fail('COMPILE_ERROR', why)
        elif c['axioms_printed'] is None:
            fail('NO_AXIOM_REPORT', 'the appended `#print axioms` produced no report')
    if c is not None and c.get('olean') and not c['timed_out'] and chk is None:
        fail('CHECKER_ERROR', 'no result from the checker: ' + job.get('checker_tail', '')[-400:])
    if chk is not None:
        if chk.get('stage') == 'read':
            fail('CHECKER_ERROR', chk.get('error', 'cannot read the compiled module'))
        elif chk.get('stage') == 'conflict':
            fail('CHECKER_ERROR', 'declarations clash with the imports of every pass: ' + ', '.join(chk.get('conflict', [])))
        elif chk.get('stage') == 'kernel':
            fail('KERNEL_REJECTED', chk.get('kernel_error', '')[:600])
        else:
            if chk['stmt_errors']:
                fail('STMT_ERROR', 'statement file does not elaborate: ' + ' | '.join(chk['stmt_errors'][:3]))
            if not chk['root_is_local'] or chk['kind'] != 'theorem':
                fail('NOT_A_THEOREM', f"{job['decl']} is a {chk['kind']}"
                     + ('' if chk['root_is_local'] else ' not declared by the proof file itself'))
            if not chk['type_match'] and not chk['stmt_errors']:
                fail('TYPE_MISMATCH', ' | '.join(chk['type_problems'][:3])[:900])
            allowed = set(a.allowed_axiom)
            if chk['declared_axioms']:
                fail('BAD_AXIOMS', 'the proof declares axioms: ' + ', '.join(chk['declared_axioms']))
            bad = sorted(set(chk['axioms']) - allowed)
            if bad:
                fail('BAD_AXIOMS', 'non-standard axioms: ' + ', '.join(bad))
            if a.no_stubs:
                bad_full = sorted(set(chk['axioms_full']) - allowed)
                if bad_full or chk['stub_deps']:
                    fail('BAD_AXIOMS', 'full closure (--no-stubs): ' + ', '.join(bad_full or chk['stub_deps']))
            if a.allow_import:
                bad_imp = [m for m in dict.fromkeys(chk['proof_imports'])
                           if m != 'Init' and not import_allowed(m, a.allow_import)]
                if bad_imp:
                    fail('BAD_IMPORT', 'imports not allowed: ' + ', '.join(bad_imp))
            if chk['foreign_modules']:
                fail('BAD_IMPORT', 'constants from outside the import closure: ' + ', '.join(chk['foreign_modules'][:5]))
            if chk['missing']:
                fail('CHECKER_ERROR', 'unknown constants in the closure: ' + ', '.join(chk['missing'][:5]))
            printed = (c or {}).get('axioms_printed')
            if printed is not None and sorted(printed) != sorted(chk['axioms_full']):
                fail('AXIOM_REPORT_MISMATCH', f"#print axioms says {printed}, the replayed closure has {chk['axioms_full']}")
    if a.wfail and c is not None and c['warnings']:
        fail('WARNINGS', f"{c['warnings']} warning(s): " + ' | '.join(c['warning_texts'][:2]))
    if not reasons:
        return 'OK', []
    return reasons[0][0], [f'{s}: {w}' for s, w in reasons]


# The trusted checker (Lean 4, run with `lean --run`); kept here so that this script is one file.
CHECKER = r'''import Lean
/-!
Trusted half of `lean_gate.py` (written to a temporary directory and run with `lean --run`).

It never imports a submitted module and never runs submitted code: each submitted `.olean` is read
as data, its declarations are replayed through the kernel on top of trusted imports, its axioms
are collected by walking the declarations themselves, and the frozen statement file is elaborated
in a separate environment built from the statement's own imports; the two elaborated types are
then compared as terms.

  lean --run LeanGateCheck.lean <jobs.tsv> <stub-module-prefixes|-> <options|->

jobs.tsv: one job per line, `id<TAB>proof.olean<TAB>stmt.lean<TAB>decl`. Options: `name=value`
separated by commas (`true`/`false` or a number), used to elaborate the statements.
Prints one line `LEAN_GATE_JSON <json>` per job on stdout.
-/
open Lean

namespace LeanGate

def names (s : NameSet) : Json :=
  Json.arr ((s.toArray.qsort Name.lt).map fun n => Json.str n.toString)

def trunc (s : String) (n : Nat := 400) : String :=
  if s.length ≤ n then s else (s.take n).toString ++ "…"

def modOf (env : Environment) (c : Name) : Option Name :=
  (env.getModuleIdxFor? c).map fun i => env.header.moduleNames[i.toNat]!

structure Walk where
  visited  : NameSet := {}
  axioms   : NameSet := {}
  stubDeps : NameSet := {}
  missing  : NameSet := {}
  modules  : NameSet := {}

/-- Axioms reachable from `root`, by walking types and values (no precomputed data is trusted).
With `boundary`, a theorem imported from a stub module is a leaf: it is recorded in `stubDeps`
(it is proved, and gated, on its own) and not entered. -/
def walk (env : Environment) (boundary : Bool) (isStub : Name → Bool) (root : Name) : Walk := Id.run do
  let kenv := env.toKernelEnv
  let mut st : Walk := {}
  let mut todo : Array Name := #[root]
  while true do
    let some c := todo.back? | break
    todo := todo.pop
    if st.visited.contains c then continue
    st := { st with visited := st.visited.insert c }
    if let some m := modOf env c then
      st := { st with modules := st.modules.insert m }
      if boundary && c != root && isStub m then
        if let some (.thmInfo _) := kenv.find? c then
          st := { st with stubDeps := st.stubDeps.insert c }
          continue
    match kenv.find? c with
    | none => st := { st with missing := st.missing.insert c }
    | some ci =>
      if ci matches .axiomInfo _ then st := { st with axioms := st.axioms.insert c }
      for d in ci.type.getUsedConstants do todo := todo.push d
      if let some v := ci.value? (allowOpaque := true) then
        for d in v.getUsedConstants do todo := todo.push d
      if let .inductInfo v := ci then
        for d in v.ctors do todo := todo.push d
  return st

/-- Alpha-equivalence that also requires equal binder annotations. Binder names are ignored: they
carry no meaning, and anonymous instance binders get hygienic names that depend on the file. -/
partial def sameTerm (a b : Expr) : Bool :=
  if a.equal b then true else
  match a, b with
  | .app f x, .app g y => sameTerm f g && sameTerm x y
  | .lam _ t x bi, .lam _ u y bj => bi == bj && sameTerm t u && sameTerm x y
  | .forallE _ t x bi, .forallE _ u y bj => bi == bj && sameTerm t u && sameTerm x y
  | .letE _ t v x _, .letE _ u w y _ => sameTerm t u && sameTerm v w && sameTerm x y
  | .mdata _ x, .mdata _ y => sameTerm x y
  | .proj s i x, .proj s' j y => s == s' && i == j && sameTerm x y
  | _, _ => false

/-- First pair of differing subterms, for the report. -/
partial def firstDiff (a b : Expr) : Option (Expr × Expr) :=
  if sameTerm a b then none else
  match a, b with
  | .app f x, .app g y => (firstDiff f g).orElse fun _ => firstDiff x y
  | .lam _ t x bi, .lam _ u y bj =>
      if bi != bj then some (a, b) else (firstDiff t u).orElse fun _ => firstDiff x y
  | .forallE _ t x bi, .forallE _ u y bj =>
      if bi != bj then some (a, b) else (firstDiff t u).orElse fun _ => firstDiff x y
  | .letE _ t v x _, .letE _ u w y _ =>
      ((firstDiff t u).orElse fun _ => firstDiff v w).orElse fun _ => firstDiff x y
  | .mdata _ x, .mdata _ y => firstDiff x y
  | .proj _ i x, .proj _ j y => if i == j then firstDiff x y else some (a, b)
  | _, _ => some (a, b)

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor" | .recInfo _ => "recursor"

/-- Same declaration, compared as data (proofs of theorems are irrelevant and not compared). -/
def sameDecl (a b : ConstantInfo) : Bool :=
  kindOf a == kindOf b && a.levelParams == b.levelParams && sameTerm a.type b.type &&
  match a, b with
  | .defnInfo x, .defnInfo y => sameTerm x.value y.value && x.safety == y.safety
  | .opaqueInfo x, .opaqueInfo y => sameTerm x.value y.value && x.isUnsafe == y.isUnsafe
  | .inductInfo x, .inductInfo y =>
      x.numParams == y.numParams && x.numIndices == y.numIndices && x.all == y.all &&
      x.ctors == y.ctors && x.isRec == y.isRec && x.isUnsafe == y.isUnsafe && x.isReflexive == y.isReflexive
  | .ctorInfo x, .ctorInfo y =>
      x.induct == y.induct && x.cidx == y.cidx && x.numParams == y.numParams && x.numFields == y.numFields
  | _, _ => true

/-- Compare `decl` in the two environments: its elaborated type, and every constant that type
depends on that either file declares itself (a constant imported by both must come from the same
module, i.e. the same `.olean`). -/
def compareStmt (envP envS : Environment) (decl declS : Name) : Array String := Id.run do
  let kP := envP.toKernelEnv
  let kS := envS.toKernelEnv
  let (some cP, some cS) := (kP.find? decl, kS.find? declS)
    | return #[if (kP.find? decl).isNone then s!"{decl} is not declared by the proof"
               else s!"{declS} is not declared by the statement"]
  let mut problems : Array String := #[]
  if cP.levelParams != cS.levelParams then
    problems := problems.push s!"universe parameters differ: {cP.levelParams} vs {cS.levelParams}"
  if !sameTerm cP.type cS.type then
    let detail := match firstDiff cP.type cS.type with
      | some (x, y) => s!"; first difference: proof has `{trunc (toString x) 300}`, statement has `{trunc (toString y) 300}`"
      | none => ""
    let kind := if cP.type.eqv cS.type then "binder annotations differ" else "the types differ"
    problems := problems.push s!"elaborated type of {decl}: {kind}{detail}"
  let mut seen : NameSet := {}
  let mut todo : Array Name := cS.type.getUsedConstants ++ cP.type.getUsedConstants
  while true do
    let some c := todo.back? | break
    todo := todo.pop
    if seen.contains c || c == decl || c == declS then continue
    seen := seen.insert c
    match modOf envP c, modOf envS c with
    | some mP, some mS =>
        if mP != mS then problems := problems.push s!"{c}: imported from {mP} by the proof, from {mS} by the statement"
    | none, none =>
        match kP.find? c, kS.find? c with
        | some a, some b =>
          if !sameDecl a b then
            problems := problems.push s!"{c}: declared differently by the proof file and the statement file ({kindOf a} vs {kindOf b})"
          else
            for d in a.type.getUsedConstants do todo := todo.push d
            if !(a matches .thmInfo _) then
              if let some v := a.value? (allowOpaque := true) then
                for d in v.getUsedConstants do todo := todo.push d
            if let .inductInfo v := a then
              for d in v.ctors do todo := todo.push d
        | none, _ => problems := problems.push s!"{c}: used by the statement, unknown to the proof environment"
        | _, none => problems := problems.push s!"{c}: used by the proof's statement, unknown to the statement environment"
    | none, some mS => problems := problems.push s!"{c}: declared by the proof file, imported from {mS} by the statement"
    | some mP, none => problems := problems.push s!"{c}: imported from {mP} by the proof, declared by the statement file"
  return problems

def importKey (imps : Array Import) : String :=
  ",".intercalate ((imps.map (·.module.toString)).qsort (· < ·)).toList

def importsJson (imps : Array Import) : Json :=
  Json.arr (imps.map fun i => Json.str i.module.toString)

def emit (fields : List (String × Json)) : IO Unit := do
  IO.println ("LEAN_GATE_JSON " ++ (Json.mkObj fields).compress)
  (← IO.getStdout).flush

def parseOpts (s : String) : Options := Id.run do
  let mut o : Options := ({} : Options).setBool `Elab.async false
  if s == "-" then return o
  for kv in s.splitOn "," do
    match kv.splitOn "=" with
    | [k, "true"] => o := o.setBool k.toName true
    | [k, "false"] => o := o.setBool k.toName false
    | [k, v] => if let some n := v.toNat? then o := o.insert k.toName (.ofNat n) else o := o.insert k.toName (.ofString v)
    | _ => pure ()
  return o

/-- Modules reachable from `roots` in the import graph recorded in `env`'s header. -/
def importClosure (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let mut idx : NameMap Nat := {}
  for i in [0:env.header.moduleNames.size] do
    idx := idx.insert env.header.moduleNames[i]! i
  let mut seen : NameSet := {}
  let mut todo := roots
  while true do
    let some m := todo.back? | break
    todo := todo.pop
    if seen.contains m then continue
    seen := seen.insert m
    if let some i := idx.find? m then
      if let some md := env.header.moduleData[i]? then
        for imp in md.imports do todo := todo.push imp.module
  return seen

end LeanGate

open LeanGate in
unsafe def main (args : List String) : IO UInt32 := do
  let [jobsFile, stubArg, optArg] := args
    | IO.eprintln "usage: lean --run LeanGateCheck.lean <jobs.tsv> <stub-prefixes|-> <options|->"; return 2
  let stubPrefixes := if stubArg == "-" then [] else (stubArg.splitOn ",").filter (· ≠ "")
  let isStub (m : Name) : Bool := stubPrefixes.any fun p => m.toString.startsWith p
  let opts := parseOpts optArg
  let sysroot ← match (← IO.getEnv "LEAN_SYSROOT") with
    | some s => pure (System.FilePath.mk s)
    | none => findSysroot
  initSearchPath sysroot
  enableInitializersExecution
  -- the submitted modules, as data
  let mut jobs : Array (String × ModuleData × String × Name × Name) := #[]
  for line in (← IO.FS.lines jobsFile) do
    let [id, olean, stmt, decl, declS] := line.splitOn "\t" | continue
    try
      let (md, _) ← readModuleData olean
      jobs := jobs.push (id, md, stmt, decl.toName, declS.toName)
    catch e =>
      emit [("id", Json.str id), ("ok", toJson false), ("stage", Json.str "read"), ("error", Json.str (toString e))]
  -- one environment with every import of every submission (trusted .olean files only)
  let mut union : Array Import := #[]
  for (_, md, _, _, _) in jobs do
    for imp in md.imports do
      unless union.any (·.module == imp.module) do union := union.push imp
  let t0 ← IO.monoMsNow
  let envU ← importModules union {} (loadExts := false)
  let t1 ← IO.monoMsNow
  let mut stmtEnvs : Std.HashMap String Environment := {}
  for (id, md, stmtFile, decl, declS) in jobs do
    let tj ← IO.monoMsNow
    let mut declared : NameSet := {}
    let mut unsafeDecls : NameSet := {}
    let mut partialDecls : NameSet := {}
    let mut consts : Std.HashMap Name ConstantInfo := {}
    for ci in md.constants do
      consts := consts.insert ci.name ci
      if ci matches .axiomInfo _ then declared := declared.insert ci.name
      if ci.isUnsafe then unsafeDecls := unsafeDecls.insert ci.name
      if ci.isPartial then partialDecls := partialDecls.insert ci.name
    let base := [("id", Json.str id), ("decl", Json.str decl.toString),
                 ("proof_imports", importsJson md.imports), ("n_constants", toJson md.constants.size),
                 ("declared_axioms", names declared), ("unsafe_decls", names unsafeDecls),
                 ("partial_decls", names partialDecls), ("root_is_local", toJson (consts.contains decl)),
                 ("ms_import_union", toJson (t1 - t0))]
    -- a declaration already in the union environment (e.g. the stub of this very node, imported by
    -- another submission) would be skipped by `replay`: such a job waits for a later pass
    let clash := md.constNames.filter envU.contains
    if !clash.isEmpty then
      emit (base ++ [("ok", toJson false), ("stage", Json.str "conflict"),
                     ("conflict", Json.arr ((clash.extract 0 5).map fun n => Json.str n.toString))])
      continue
    -- kernel: replay every declaration of the submission
    let mut envP? : Option Environment := none
    let mut kernelErr := ""
    try
      envP? := some (← envU.replay consts)
    catch e =>
      kernelErr := toString e
    let some envP := envP?
      | emit (base ++ [("ok", toJson false), ("stage", Json.str "kernel"), ("kernel_error", Json.str (trunc kernelErr 2000))])
        continue
    -- axioms: own closure (stub theorems as leaves) and full closure (what `#print axioms` reports)
    let own := walk envP true isStub decl
    let full := walk envP false isStub decl
    let allowedMods := importClosure envU (md.imports.map (·.module))
    let foreign := full.modules.toArray.filter fun m => !allowedMods.contains m
    let kind := match envP.toKernelEnv.find? decl with
      | some ci => kindOf ci | none => "missing"
    -- the frozen statement, elaborated on exactly its own imports
    let mut stmtErrors : Array String := #[]
    let mut problems : Array String := #[]
    let mut stmtImps : Array Import := #[]
    try
      let input ← IO.FS.readFile stmtFile
      let inputCtx := Parser.mkInputContext input stmtFile
      let (_, parserState, hdrMsgs) ← Parser.parseHeader inputCtx
      let (imps, _, _) ← Elab.parseImports input stmtFile
      stmtImps := imps
      let key := importKey imps
      let mut envS0? := stmtEnvs[key]?
      if envS0?.isNone then
        -- `importModules` (through `withImporting`) clears the flag on exit: set it again
        enableInitializersExecution
        let e ← importModules imps opts (loadExts := true)
        stmtEnvs := stmtEnvs.insert key e
        envS0? := some e
      let some envS0 := envS0? | throw (IO.userError "no statement environment")
      let st ← Elab.IO.processCommands inputCtx parserState
        (Elab.Command.mkState (envS0.setMainModule `LeanGate_Target) hdrMsgs opts)
      for m in st.commandState.messages.toList do
        if m.severity == .error then stmtErrors := stmtErrors.push (trunc (← m.toString) 500)
      if stmtErrors.isEmpty then
        problems := compareStmt envP st.commandState.env decl declS
    catch e =>
      stmtErrors := stmtErrors.push s!"statement check failed: {e}"
    let tk ← IO.monoMsNow
    emit (base ++ [("ok", toJson true), ("stage", Json.str "done"), ("kind", Json.str kind),
          ("axioms", names own.axioms), ("axioms_full", names full.axioms),
          ("stub_deps", names own.stubDeps), ("missing", names (own.missing.union full.missing)),
          ("foreign_modules", Json.arr (foreign.map fun m => Json.str m.toString)),
          ("closure_size", toJson full.visited.size),
          ("stmt_imports", importsJson stmtImps),
          ("stmt_errors", Json.arr (stmtErrors.map Json.str)),
          ("type_match", toJson (stmtErrors.isEmpty && problems.isEmpty)),
          ("type_problems", Json.arr (problems.map Json.str)),
          ("ms_job", toJson (tk - tj))])
  return 0
'''


def human_line(r):
    st = r['status']
    sm = r['statement_match']
    stmt = ','.join(k for k in ('type', 'text') if sm.get(k)) or 'none'
    line = f"{r['name']}: {st}"
    if r['axioms'] is not None:
        line += f"  axioms=[{', '.join(r['axioms'])}]"
    if r['stub_deps']:
        line += f"  stub_deps={len(r['stub_deps'])}"
    line += f"  stmt={stmt}  {r['seconds']:.0f}s"
    if st != 'OK' and r['reasons']:
        line += '  -- ' + r['reasons'][0][:300]
    return line


def closure_report(results, decl_rx):
    """Stub dependencies of the gated nodes: failed ones, ones outside this run, cycles."""
    by = {r['name']: r for r in results}
    deps, outside, failed = {}, set(), set()
    for r in results:
        ds = []
        for dname in r['stub_deps'] or []:
            m = decl_rx.fullmatch(dname) if decl_rx else None
            n = m.group(1) if m else dname
            if n in by:
                ds.append(n)
                if by[n]['status'] != 'OK':
                    failed.add(f"{r['name']} <- {n} ({by[n]['status']})")
            else:
                outside.add(n)
        deps[r['name']] = ds
    cycles, state = [], {}

    def visit(n, stack):
        state[n] = 1
        for d in deps.get(n, []):
            if state.get(d) == 1:
                cycles.append(' -> '.join(stack[stack.index(d):] + [d]) if d in stack else f'{n} -> {d}')
            elif not state.get(d):
                visit(d, stack + [d])
        state[n] = 2
    for n in sorted(deps):
        if not state.get(n):
            visit(n, [n])
    users = sum(1 for d in deps.values() if d) + sum(1 for r in results if r['stub_deps'] and not deps[r['name']])
    return {'nodes_with_stub_deps': users, 'failed_deps': sorted(failed),
            'deps_outside_run': sorted(outside), 'cycles': cycles}


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split('\n\n')[0],
                                 formatter_class=argparse.RawDescriptionHelpFormatter, epilog=__doc__)
    ap.add_argument('nodes', nargs='*', help='node names, substituted for {n} in the patterns')
    ap.add_argument('--project', default='.', help='Lake project whose toolchain and LEAN_PATH are used')
    ap.add_argument('--proof-pattern'); ap.add_argument('--stmt-pattern'); ap.add_argument('--decl-pattern')
    ap.add_argument('--proof'); ap.add_argument('--stmt'); ap.add_argument('--decl')
    ap.add_argument('--name', help='node name for --proof/--stmt (default: the last component of --decl)')
    ap.add_argument('--stmt-decl', help="the statement file's declaration, when its name differs from --decl")
    ap.add_argument('--stmt-decl-pattern',
                    help="the statement file's declaration, when its name differs from --decl-pattern's "
                         "(e.g. proofs name the theorem `solution`, statements `Ns.{n}`)")
    ap.add_argument('--all', action='store_true', help='every node matching --proof-pattern')
    ap.add_argument('--stub-module-prefix', action='append', default=[],
                    help='modules whose theorems are stubs (sorried statements of other, separately gated nodes)')
    ap.add_argument('--no-stubs', action='store_true', help='no stub dependencies: the full closure must be standard')
    ap.add_argument('--allow-import', action='append', default=[], help='allowed import (module prefix); repeatable')
    ap.add_argument('--allowed-axiom', action='append', default=None,
                    help=f"replace the allowed axiom set (default: {', '.join(STANDARD_AXIOMS)})")
    ap.add_argument('--lean-option', action='append', default=[], help='name=value, passed as -D to lean')
    ap.add_argument('-j', '--jobs', type=int, default=1, help='parallel compiles (each is one Lean process)')
    ap.add_argument('--timeout', type=int, default=1800, help='seconds per compile')
    ap.add_argument('--wfail', action='store_true', help='warnings fail the gate')
    ap.add_argument('--all-checks', action='store_true',
                    help='run every layer even after a pre-check failed (for testing the gate)')
    ap.add_argument('--sandbox', choices=['auto', 'on', 'off'], default='auto',
                    help='auto: sandbox-exec on macOS, bwrap on Linux when it works, otherwise none (said in '
                         'the summary); on: fail without a sandbox; off: none')
    ap.add_argument('--version', action='version', version=f'lean_gate {GATE_VERSION}')
    ap.add_argument('--tmp-root', help='parent of the temporary directory (default: the system one)')
    ap.add_argument('--keep-tmp', action='store_true')
    ap.add_argument('--json-dir', help='write <dir>/<name>.json per node')
    ap.add_argument('--jsonl', help='write one JSON line per node to this file')
    ap.add_argument('--status-file', help='merge one human line per node into this file (sorted)')
    a = ap.parse_intermixed_args(argv)
    a.allowed_axiom = a.allowed_axiom or list(STANDARD_AXIOMS)
    project = Path(a.project).resolve()

    jobs = []
    decl_rx = None
    if a.proof or a.stmt or a.decl:
        if not (a.proof and a.stmt and a.decl):
            ap.error('--proof, --stmt and --decl go together')
        jobs.append({'name': a.name or (a.stmt_decl or a.decl).rsplit('.', 1)[-1], 'proof': a.proof,
                     'stmt': a.stmt, 'decl': a.decl, 'stmt_decl': a.stmt_decl or a.decl})
    else:
        if not (a.proof_pattern and a.stmt_pattern and a.decl_pattern):
            ap.error('give --proof/--stmt/--decl, or the three patterns and node names')
        # stub dependencies are other nodes' statements, so they are named after the statement pattern
        decl_rx = re.compile(re.escape(a.stmt_decl_pattern or a.decl_pattern).replace(re.escape('{n}'), r'(.+)'))
        names = list(a.nodes)
        if a.all:
            prx = re.compile(re.escape(a.proof_pattern).replace(re.escape('{n}'), r'(.+)'))
            base = project
            for p in sorted(base.glob(a.proof_pattern.replace('{n}', '*'))):
                m = prx.fullmatch(str(p.relative_to(base)))
                if m and m.group(1) not in names:
                    names.append(m.group(1))
        if not names:
            ap.error('no nodes')
        for n in names:
            jobs.append({'name': n, 'proof': a.proof_pattern.format(n=n), 'stmt': a.stmt_pattern.format(n=n),
                         'decl': a.decl_pattern.format(n=n),
                         'stmt_decl': (a.stmt_decl_pattern or a.decl_pattern).format(n=n)})
    for i, j in enumerate(jobs):
        j['id'] = f'j{i:03d}'
        for k in ('proof', 'stmt'):
            p = Path(j[k])
            j[k] = str(p if p.is_absolute() else project / p)

    sandbox = choose_sandbox(a.sandbox)
    t_start = time.time()
    tc = Toolchain(project)
    work = os.path.realpath(tempfile.mkdtemp(prefix='lean_gate_', dir=a.tmp_root))
    if Path(work).is_relative_to(project):
        raise SystemExit('lean_gate: the temporary directory must lie outside the project')
    runner = Runner(tc, work, sandbox)

    # pre-checks (text)
    for j in jobs:
        j['t0'] = time.time()
        missing = [k for k in ('proof', 'stmt') if not Path(j[k]).is_file()]
        if missing:
            j['missing'] = 'missing ' + ' and '.join(f'{k} file {j[k]}' for k in missing)
            j['tokens'], j['text_match'] = [], None
            continue
        ptext, stext = Path(j['proof']).read_text(), Path(j['stmt']).read_text()
        j['tokens'] = scan_tokens(ptext)
        sp = text_signature(ptext, j['decl'].rsplit('.', 1)[-1])
        ss = text_signature(stext, j['stmt_decl'].rsplit('.', 1)[-1])
        j['text_match'] = (sp is not None and sp == ss)
        j['pre_ok'] = not j['tokens'] and j['text_match']

    # compile, in parallel, each in its own directory
    todo = [j for j in jobs if not j.get('missing') and (j['pre_ok'] or a.all_checks)]

    def comp(j):
        try:
            j['compile'] = compile_proof(runner, j, a.lean_option, a.timeout)
        except Exception as e:  # noqa: BLE001 - reported per node
            j['compile'] = {'exit': None, 'timed_out': False, 'seconds': 0, 'errors': 1, 'warnings': 0,
                            'first_errors': [f'gate error: {e}'], 'warning_texts': [], 'other_output': [],
                            'axioms_printed': None, 'olean': None}
    with cf.ThreadPoolExecutor(max_workers=max(1, a.jobs)) as ex:
        list(ex.map(comp, todo))

    # the trusted checker, once for every compiled node
    to_check = [j for j in todo if j['compile']['olean'] and not j['compile']['timed_out']]
    # One checker process per pass. A submission that declares a name already present in the union of
    # the pass's imports (typically its own stub, imported by a node that depends on it) is deferred to a
    # later pass without those imports; passes = depth of the dependency graph among the gated nodes.
    checker_meta, pending, npass = None, to_check, 0
    while pending:
        res, checker_meta = run_checker(runner, pending, a.stub_module_prefix, a.lean_option,
                                        timeout=900 + 300 * len(pending), npass=npass)
        npass += 1
        deferred = [j for j in pending if (res.get(j['id']) or {}).get('stage') == 'conflict']
        for j in pending:
            j['check'] = res.get(j['id'])
            j['checker_tail'] = checker_meta['output_tail']
        if not deferred or len(deferred) == len(pending):
            break        # done, or no progress (left as conflicts: CHECKER_ERROR)
        pending = deferred

    # results
    results = []
    for j in jobs:
        status, reasons = decide(j, a)
        c, chk = j.get('compile'), j.get('check') or {}
        done = chk.get('stage') == 'done'
        secs = (c or {}).get('seconds', 0) + (chk.get('ms_job', 0) / 1000 if done else 0)
        r = {
            'name': j['name'], 'decl': j['decl'], 'stmt_decl': j['stmt_decl'], 'status': status, 'reasons': reasons,
            'proof': os.path.relpath(j['proof'], project), 'stmt': os.path.relpath(j['stmt'], project),
            'proof_sha256': sha256(j['proof']) if not j.get('missing') else None,
            'stmt_sha256': sha256(j['stmt']) if Path(j['stmt']).is_file() else None,
            'axioms': chk.get('axioms') if done else None,
            'axioms_full': chk.get('axioms_full') if done else None,
            'axioms_printed': (c or {}).get('axioms_printed'),
            'allowed_axioms': sorted(a.allowed_axiom),
            'stub_deps': chk.get('stub_deps', []) if done else [],
            'statement_match': {'type': chk.get('type_match') if done else None, 'text': j.get('text_match'),
                                'type_problems': chk.get('type_problems', []) if done else []},
            'kernel_replay': ('ok' if done else ('rejected' if chk.get('stage') == 'kernel' else None)),
            'tokens': j.get('tokens', []),
            'imports': list(dict.fromkeys(chk['proof_imports'])) if chk.get('proof_imports') else None,
            'declared_axioms': chk.get('declared_axioms', []),
            'compile': {k: c[k] for k in ('exit', 'timed_out', 'seconds', 'errors', 'warnings',
                                          'first_errors', 'warning_texts')} if c else None,
            'closure_size': chk.get('closure_size'),
            'lean_version': tc.version, 'mathlib_rev': tc.mathlib_rev, 'sandbox': sandbox,
            'lean_options': a.lean_option, 'gate_version': GATE_VERSION,
            'seconds': round(secs, 1),
        }
        results.append(r)

    for r in results:
        print(human_line(r), flush=True)
    ok = sum(1 for r in results if r['status'] == 'OK')
    counts = {}
    for r in results:
        counts[r['status']] = counts.get(r['status'], 0) + 1
    clos = closure_report(results, decl_rx) if len(results) > 1 else None
    summary = (f"lean_gate: {ok}/{len(results)} OK"
               + ('' if ok == len(results) else ' (' + ', '.join(f'{k} {v}' for k, v in sorted(counts.items()) if k != 'OK') + ')')
               + f" | Lean {tc.short_version} | sandbox {sandbox if sandbox != 'none' else 'off'} | {time.time() - t_start:.0f}s")
    if checker_meta and (checker_meta['exit'] != 0 or checker_meta['timed_out']):
        summary += f" | checker exit {checker_meta['exit']}{' (timeout)' if checker_meta['timed_out'] else ''}"
    if npass > 1:
        summary += f' | {npass} checker passes'
    print(summary)
    if clos and (clos['nodes_with_stub_deps'] or clos['cycles']):
        print(f"closure: {clos['nodes_with_stub_deps']} node(s) rely on stub theorems; "
              f"failed deps: {', '.join(clos['failed_deps']) or 'none'}; "
              f"outside this run: {', '.join(clos['deps_outside_run']) or 'none'}; "
              f"cycles: {'; '.join(clos['cycles']) or 'none'}")

    if a.json_dir:
        Path(a.json_dir).mkdir(parents=True, exist_ok=True)
        for r in results:
            (Path(a.json_dir) / f"{r['name']}.json").write_text(json.dumps(r, indent=1, ensure_ascii=False) + '\n')
    if a.jsonl:
        with open(a.jsonl, 'w') as f:
            for r in results:
                f.write(json.dumps(r, ensure_ascii=False) + '\n')
            if clos:
                f.write(json.dumps({'closure': clos}, ensure_ascii=False) + '\n')
    if a.status_file:
        sf = Path(a.status_file)
        keep = []
        if sf.exists():
            gated = {r['name'] for r in results}
            # node lines only (an older gate wrapped its axiom lists over several lines)
            keep = [l for l in sf.read_text().splitlines()
                    if re.match(r"[\w'.]+: [A-Z_]+\b", l) and l.split(':', 1)[0] not in gated]
        sf.write_text('\n'.join(sorted(keep + [human_line(r) for r in results])) + '\n')

    if not a.keep_tmp:
        shutil.rmtree(work, ignore_errors=True)
    else:
        print(f'kept {work}', file=sys.stderr)
    bad_closure = clos and (clos['failed_deps'] or clos['cycles'])
    return 0 if ok == len(results) and not bad_closure else 1


if __name__ == '__main__':
    sys.exit(main())
