"""The CI checks of lean-proof-guard, one subcommand each. Every check that writes a JSON verdict
gives it an `ok` field; `record` collects those fields with the exact versions used.

All commands run from the Lake package directory (the current directory by default).
"""
import argparse
import glob
import hashlib
import json
import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

from . import __version__
from .config import STANDARD_AXIOMS, load

HERE = Path(__file__).resolve().parent
ENV_AUDIT = HERE / 'lean' / 'EnvAudit.lean'
ENV_AUDIT_NEG = HERE / 'lean' / 'EnvAuditNeg.lean'


def write_json(path, data):
    if path:
        Path(path).parent.mkdir(parents=True, exist_ok=True)
        Path(path).write_text(json.dumps(data, indent=1) + '\n')


def run(*cmd, cwd=None):
    try:
        return subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, check=True).stdout.strip()
    except (OSError, subprocess.CalledProcessError):
        return None


# ---------------------------------------------------------------- environment audit

def env_audit(a):
    cfg = load(a.config)['env_audit'] if a.config and Path(a.config).exists() else {}
    roots = a.root or cfg.get('roots', [])
    prefixes = a.module_prefix or cfg.get('module_prefixes', [])
    excluded = a.exclude_module_prefix or cfg.get('exclude_module_prefixes', [])
    names = a.names or cfg.get('names_files', [])
    allowed = a.allow_axiom or (load(a.config)['project']['allowed_axioms'] if a.config and Path(a.config).exists()
                                else STANDARD_AXIOMS)
    if not roots:
        print('::error::env-audit: no root module (give --root or [env_audit] roots)')
        return 2
    cmd = ['lake', 'env', 'lean', '--run', str(ENV_AUDIT)]
    for flag, values in (('--root', roots), ('--module-prefix', prefixes), ('--exclude-module-prefix', excluded),
                         ('--allow-axiom', allowed), ('--names', names)):
        for v in values:
            cmd += [flag, v]
    if a.json:
        Path(a.json).parent.mkdir(parents=True, exist_ok=True)
        cmd += ['--json', str(Path(a.json).resolve())]
    print('$ ' + ' '.join(cmd), flush=True)
    return subprocess.run(cmd).returncode


NATIVE = '<native_decide axiom>'
NEG_EXPECTED = {
    ('EnvAuditNeg.userAxiom', 'is an axiom'),
    ('EnvAuditNeg.usesSorry', 'uses sorryAx'),
    ('EnvAuditNeg.usesUserAxiom', 'uses the axiom EnvAuditNeg.userAxiom'),
    ('EnvAuditNeg.usesNativeDecide', f'uses the axiom {NATIVE}'),
    (NATIVE, 'is an axiom'),
    ('EnvAuditNeg.unsafeDef', 'is unsafe'),
    ('EnvAuditNeg.partialDef', 'is opaque'),
    ('EnvAuditNeg.implementedByDef', 'is implemented_by EnvAuditNeg.unsafeDef'),
    ('EnvAuditNeg.externDef', 'is opaque'),
    ('EnvAuditNeg.externDef', 'is extern'),
    ('EnvAuditNeg.Forged.ctorIdx._impl', 'is unsafe'),
    ('EnvAuditNeg.Forged.ctorIdx', 'is implemented_by EnvAuditNeg.Forged.ctorIdx._impl'),
    ('sorryAx', 'non-standard axiom reachable from the audited modules'),
    ('EnvAuditNeg.userAxiom', 'non-standard axiom reachable from the audited modules'),
    (NATIVE, 'non-standard axiom reachable from the audited modules'),
}


def _native(text):
    return ' '.join(NATIVE if 'native_decide' in w or w.startswith('_native') else w for w in text.split(' '))


def env_audit_selftest(a):
    """Compile EnvAuditNeg.lean on its own with the project's toolchain and require the audit to
    report exactly the planted violations. `native_decide` produces a private auxiliary axiom whose
    name varies between Lean versions; it is normalised."""
    lean = a.lean or 'lean'
    with tempfile.TemporaryDirectory() as tmp:
        t = Path(tmp)
        shutil.copy(ENV_AUDIT_NEG, t / ENV_AUDIT_NEG.name)
        c = subprocess.run([lean, '-R', tmp, '-o', str(t / 'EnvAuditNeg.olean'), str(t / ENV_AUDIT_NEG.name)],
                           capture_output=True, text=True)
        if c.returncode != 0:
            print(c.stdout + c.stderr)
            print('::error::env-audit-selftest: the test module does not compile')
            return 1
        report = t / 'report.json'
        r = subprocess.run([lean, '--run', str(ENV_AUDIT), '--root', 'EnvAuditNeg', '--json', str(report)],
                           env=dict(os.environ, LEAN_PATH=tmp), capture_output=True, text=True)
        print(r.stdout + r.stderr, end='')
        if r.returncode != 1:
            print(f'::error::env-audit-selftest: the audit exited with {r.returncode}, not 1')
            return 1
        data = json.loads(report.read_text())
    found = {(_native(v['declaration']), _native(v['problem'])) for v in data['violations']}
    failed = False
    for item in sorted(NEG_EXPECTED - found):
        print(f'::error::env-audit-selftest: not reported: {item}')
        failed = True
    for item in sorted(found - NEG_EXPECTED):
        print(f'::error::env-audit-selftest: reported but not expected: {item}')
        failed = True
    if 'EnvAuditNeg.structRec._unsafe_rec' not in data['compiler_unsafe_rec_auxiliaries']:
        print('::error::env-audit-selftest: structRec._unsafe_rec not seen as a compiler auxiliary')
        failed = True
    # Lean generates `T.ctorIdx` with an unsafe `_impl` since 4.36.
    version = tuple(int(x) for x in re.findall(r'\d+', data.get('lean_version', ''))[:2])
    if version >= (4, 36):
        for name in ('EnvAuditNeg.Colour.ctorIdx', 'EnvAuditNeg.Colour.ctorIdx._impl'):
            if name not in data.get('compiler_ctor_idx_auxiliaries', []):
                print(f'::error::env-audit-selftest: {name} not seen as a compiler auxiliary')
                failed = True
    write_json(a.json, {'tool': 'lean-proof-guard env-audit-selftest', 'expected': len(NEG_EXPECTED),
                        'found': len(found), 'ok': not failed})
    if not failed:
        print(f'env-audit-selftest: all {len(NEG_EXPECTED)} planted violations reported, nothing else')
    return 1 if failed else 0


# ---------------------------------------------------------------- headline `#print axioms`

AXIOM_RX = re.compile(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")


def headline_axioms(a):
    audit = Path(a.file)
    allowed = set(a.allow_axiom or STANDARD_AXIOMS)
    expected = [line.split()[2] for line in audit.read_text().splitlines() if line.startswith('#print axioms ')]
    if not expected:
        print(f'::error::{audit}: no `#print axioms` lines')
        return 1
    proc = subprocess.run(['lake', 'env', 'lean', str(audit)], capture_output=True, text=True)
    output = proc.stdout + proc.stderr
    print(output, end='')
    reports = {}
    for m in AXIOM_RX.finditer(output):
        reports[m.group(1)] = {x.strip() for x in (m.group(2) or '').replace('\n', ' ').split(',') if x.strip()}
    failures = [] if proc.returncode == 0 else [f'lean exited with status {proc.returncode}']
    for name in expected:
        if name not in reports:
            failures.append(f'{name}: no axiom report')
        elif reports[name] - allowed:
            failures.append(f'{name}: non-standard axioms {sorted(reports[name] - allowed)}')
    write_json(a.json, {'tool': 'lean-proof-guard headline-axioms', 'audit_file': str(audit),
                        'allowed': sorted(allowed),
                        'theorems': {n: sorted(reports[n]) if n in reports else None for n in expected},
                        'failures': failures, 'ok': not failures})
    for f in failures:
        print(f'::error::headline-axioms: {f}')
    if not failures:
        print(f'headline-axioms: {len(expected)} theorems, allowed axioms only')
    return 1 if failures else 0


# ---------------------------------------------------------------- lake comparator

def _bundled(prefix, tool):
    return Path(prefix) / 'bin' / tool


KERNEL_BINARIES = {'nanoda': 'nanoda_bin', 'con-ron': 'con-ron', 'con-leche': 'con-leche', 'lean4lean': 'lean4lean'}


def comparator(a):
    for cmd in ('bwrap', 'lake', 'lean'):
        if not shutil.which(cmd) and not a.no_sandbox:
            print(f'::error::comparator: {cmd} is required')
            return 2
    prefix = run('lean', '--print-prefix')
    if not prefix or not _bundled(prefix, 'leanexport').exists():
        print('::error::comparator: the toolchain bundles no leanexport (lake comparator needs Lean v4.35.0 or later)')
        return 2
    source = json.loads(Path(a.config_json).read_text())
    if 'external_kernels' in source:
        print('note: comparator.json names external_kernels itself; those are used as given')
        kernels_used = sorted(source['external_kernels'])
        judged = source
    else:
        judged = dict(source)
        judged.pop('enable_nanoda', None)
        judged['external_kernels'] = {}
        for k in a.external_kernel:
            binary = _bundled(prefix, KERNEL_BINARIES.get(k, k))
            if not binary.exists():
                print(f'::error::comparator: the toolchain does not bundle {binary.name} (external kernel {k})')
                return 2
            judged['external_kernels'][k] = [str(binary)]
        kernels_used = sorted(judged['external_kernels'])
    with tempfile.TemporaryDirectory() as tmp:
        cfg = Path(tmp) / 'comparator.json'
        cfg.write_text(json.dumps(judged, indent=2) + '\n')
        cmd = ['lake', 'comparator', '--config', str(cfg)] + (['--paranoid'] if a.paranoid else []) \
            + (['--inadvisably-no-sandbox'] if a.no_sandbox else [])
        print('$ ' + ' '.join(cmd), flush=True)
        start = time.time()
        p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        lines = []
        for line in p.stdout:
            print(line, end='', flush=True)
            lines.append(line.rstrip('\n'))
        status = p.wait()
    files = sorted({f for pat in a.challenge_glob for f in glob.glob(pat, recursive=True) if Path(f).is_file()})
    sums = {f: hashlib.sha256(Path(f).read_bytes()).hexdigest() for f in files}
    pinned_ok = None
    if a.challenge_sha256_file:
        want = {}
        for line in Path(a.challenge_sha256_file).read_text().splitlines():
            if line.strip():
                h, f = line.split(None, 1)
                want[f.lstrip('*').strip()] = h
        pinned_ok = all(sums.get(f) == h for f, h in want.items())
        if not pinned_ok:
            print(f'::error::comparator: the challenge files differ from {a.challenge_sha256_file}')
    ok = status == 0 and any('Your solution is okay!' in l for l in lines) and pinned_ok is not False
    write_json(a.json, {
        'tool': 'lake comparator', 'exit_status': status, 'seconds': int(time.time() - start), 'ok': ok,
        'paranoid': a.paranoid, 'sandbox': not a.no_sandbox,
        'challenge_sha256': sums, 'challenge_sha256_file_matches': pinned_ok,
        'theorem_names': source.get('theorem_names'), 'definition_names': source.get('definition_names'),
        'permitted_axioms': source.get('permitted_axioms'), 'external_kernels': kernels_used,
        'last_lines': [l for l in lines if 'sorry' not in l][-40:],
    })
    if a.json:
        Path(a.json).with_suffix('.log').write_text('\n'.join(lines) + '\n')
    return 0 if ok else (status or 1)


# ---------------------------------------------------------------- path dependencies

def _toml_require_set_copy(text, name):
    """Set `copy = true` in the [[require]] table whose name is `name`; None if there is none."""
    rx = re.compile(r'(?ms)^\[\[require\]\]\s*\n(.*?)(?=^\[|\Z)')
    for m in rx.finditer(text):
        body = m.group(1)
        if not re.search(r'(?m)^\s*name\s*=\s*"' + re.escape(name) + r'"\s*$', body):
            continue
        if re.search(r'(?m)^\s*copy\s*=', body):
            new = re.sub(r'(?m)^(\s*copy\s*=\s*).*$', r'\1true', body, count=1)
        else:
            new = re.sub(r'(?m)^(\s*path\s*=.*)$', r'\1\ncopy = true', body, count=1)
        return text[:m.start(1)] + new + text[m.end(1):]
    return None


def vendor_path_deps(a):
    """Copy every path dependency that lies outside the package into `.lake/packages/<name>` and set
    `copy = true` for it, in the lakefile and the manifest (this checkout only).

    `lake comparator` and `lake check` sandbox the build with `bwrap`: the home directories are
    covered and only the package directory comes back, so a `path = "../.."` dependency (a library
    one level up, with the Palomar package in a subdirectory) is not found. With `copy = true`, Lake
    materializes a path dependency as `.lake/packages/<name>` and, when that directory exists, uses it
    without reading the original. Lake's own copy cannot be used here: it copies `.git` and `.lake`
    too, and when the dependency contains the package it recurses into its own destination. This
    copy leaves out every `.git` and `.lake` and the package directory itself, and runs no code."""
    pkg = Path('.').resolve()
    manifest_path = Path('lake-manifest.json')
    if not manifest_path.exists():
        print('vendor-path-deps: no lake-manifest.json; nothing to do')
        return 0
    manifest = json.loads(manifest_path.read_text())
    packages_dir = pkg / manifest.get('packagesDir', '.lake/packages')
    lakefile = Path('lakefile.toml')
    lake_text = lakefile.read_text() if lakefile.exists() else None
    done, report = False, []
    for entry in manifest.get('packages', []):
        if entry.get('type') != 'path':
            continue
        src = (pkg / entry['dir']).resolve()
        if src == pkg or pkg in src.parents:
            report.append({'name': entry['name'], 'dir': entry['dir'], 'vendored': False,
                           'reason': 'inside the package directory'})
            continue
        if not src.is_dir():
            print(f"::error::vendor-path-deps: {entry['name']}: {entry['dir']} is not a directory")
            return 1
        dst = packages_dir / entry['name']
        skip_pkg = pkg if src in pkg.parents else None

        def ignore(d, names, skip_pkg=skip_pkg):
            out = {n for n in names if n in ('.git', '.lake')}
            if skip_pkg is not None:
                out |= {n for n in names if (Path(d) / n).resolve() == skip_pkg}
            return out

        if dst.exists():
            shutil.rmtree(dst)
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copytree(src, dst, symlinks=True, ignore=ignore)
        if not entry.get('inherited'):
            if lake_text is None:
                print(f"::error::vendor-path-deps: {entry['name']} is required by a lakefile.lean; "
                      'only lakefile.toml can be rewritten')
                return 1
            new = _toml_require_set_copy(lake_text, entry['name'])
            if new is None:
                print(f"::error::vendor-path-deps: no [[require]] named {entry['name']} in lakefile.toml")
                return 1
            lake_text = new
        entry['copy'] = True
        done = True
        files = sum(len(f) for _, _, f in os.walk(dst))
        report.append({'name': entry['name'], 'dir': entry['dir'], 'vendored': True,
                       'to': str(dst.relative_to(pkg)), 'files': files})
        print(f"vendor-path-deps: {entry['name']} ({entry['dir']}) copied to {dst.relative_to(pkg)}, {files} files")
    if done:
        manifest_path.write_text(json.dumps(manifest, indent=1) + '\n')
        if lake_text is not None:
            lakefile.write_text(lake_text)
        print('lakefile.toml and lake-manifest.json (this checkout only): copy = true')
    elif not report:
        print('vendor-path-deps: no path dependencies')
    write_json(a.json, {'tool': 'vendor-path-deps', 'ok': True, 'dependencies': report})
    return 0


# ---------------------------------------------------------------- lake check

def set_default_targets(a):
    lakefile = Path('lakefile.toml')
    if not lakefile.exists():
        print('::error::set-default-targets: only lakefile.toml is supported (no lakefile.toml here)')
        return 2
    text = lakefile.read_text()
    new = 'defaultTargets = [' + ', '.join(json.dumps(t) for t in a.target) + ']'
    rx = re.compile(r'(?ms)^defaultTargets\s*=\s*\[.*?\]')
    if rx.search(text):
        text = rx.sub(new, text, count=1)
    else:
        # top-level keys must precede the first table
        m = re.search(r'(?m)^\[', text)
        text = text[:m.start()] + new + '\n\n' + text[m.start():] if m else text + '\n' + new + '\n'
    lakefile.write_text(text)
    print(f'lakefile.toml (this checkout only): {new}')
    return 0


def kernel_check(a):
    cmd = ['lake', 'check'] + (['--paranoid'] if a.paranoid else []) + (['--inadvisably-no-sandbox'] if a.no_sandbox else [])
    print('$ ' + ' '.join(cmd), flush=True)
    start = time.time()
    p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    lines = []
    log = open(a.log, 'w') if a.log else None
    for line in p.stdout:
        print(line, end='', flush=True)
        lines.append(line.rstrip('\n'))
        if log:
            log.write(line)
    status = p.wait()
    if log:
        log.close()
    keep = ('kernel', 'axiom', 'accept', 'reject', 'checker')
    write_json(a.json, {
        'tool': 'lake check', 'paranoid': a.paranoid, 'sandbox': not a.no_sandbox, 'exit_status': status,
        'seconds': int(time.time() - start), 'ok': status == 0,
        'default_targets': _default_targets(),
        'verdict_lines': [l for l in lines if any(k in l.lower() for k in keep)][-60:],
    })
    return status


def _default_targets():
    try:
        import tomllib
        return tomllib.loads(Path('lakefile.toml').read_text()).get('defaultTargets')
    except (OSError, ValueError):
        return None


# ---------------------------------------------------------------- run records

def record(a):
    manifest = {}
    try:
        manifest = json.loads(Path('lake-manifest.json').read_text())
    except (OSError, ValueError):
        pass
    rec = {
        'job': a.job,
        'lean_proof_guard': {'version': __version__, 'ref': os.environ.get('LEAN_PROOF_GUARD_REF')},
        'commit': os.environ.get('GITHUB_SHA') or run('git', 'rev-parse', 'HEAD'),
        'ref': os.environ.get('GITHUB_REF'),
        'run': {k: os.environ.get(v) for k, v in
                [('id', 'GITHUB_RUN_ID'), ('attempt', 'GITHUB_RUN_ATTEMPT'), ('event', 'GITHUB_EVENT_NAME'),
                 ('workflow', 'GITHUB_WORKFLOW'), ('repository', 'GITHUB_REPOSITORY')]},
        'runner': {'os': os.environ.get('RUNNER_OS'), 'arch': os.environ.get('RUNNER_ARCH'),
                   'image': os.environ.get('ImageOS'), 'image_version': os.environ.get('ImageVersion'),
                   'platform': platform.platform()},
        'lean_toolchain_file': Path('lean-toolchain').read_text().strip() if Path('lean-toolchain').exists() else None,
        'lean_version': run('lean', '--version'),
        'lean_githash': run('lean', '--githash'),
        'lake_version': run('lake', '--version'),
        'lean_action': os.environ.get('LEAN_ACTION'),
        'packages': [{k: pkg.get(k) for k in ('name', 'type', 'url', 'rev', 'inputRev', 'scope')}
                     for pkg in manifest.get('packages', [])],
    }
    if a.build_log and Path(a.build_log).exists():
        log = Path(a.build_log).read_text(errors='replace')
        rec['build_log'] = {
            'warnings': len(re.findall(r'^warning:', log, re.M)),
            'sorry_warnings': len(re.findall(r"declaration uses ['`]sorry['`]", log)),
            'errors': len(re.findall(r'^error:', log, re.M)),
        }
    results = {}
    for item in a.result:
        name, _, path = item.partition('=')
        f = Path(path)
        if not f.exists():
            results[name] = 'absent'
            continue
        try:
            results[name] = json.loads(f.read_text()).get('ok')
        except (ValueError, AttributeError):
            results[name] = 'unreadable'
    rec['results'] = results
    write_json(a.out, rec)
    print(json.dumps(rec, indent=1))
    return 0


# ---------------------------------------------------------------- argument parsing

def add_parsers(sub):
    p = sub.add_parser('env-audit', help='audit every declaration of the audited modules (EnvAudit.lean)')
    p.add_argument('--config', default='lean-proof-guard.toml', help='read roots etc. from [env_audit]')
    p.add_argument('--root', action='append', default=[])
    p.add_argument('--module-prefix', action='append', default=[])
    p.add_argument('--exclude-module-prefix', action='append', default=[])
    p.add_argument('--allow-axiom', action='append', default=[])
    p.add_argument('--names', action='append', default=[])
    p.add_argument('--json')
    p.set_defaults(func=env_audit)

    p = sub.add_parser('env-audit-selftest', help='show that the audit rejects a module built to fail it')
    p.add_argument('--lean', help='lean executable (default: lean on PATH)')
    p.add_argument('--json')
    p.set_defaults(func=env_audit_selftest)

    p = sub.add_parser('headline-axioms', help='run a file of `#print axioms` lines and check every report')
    p.add_argument('file')
    p.add_argument('--allow-axiom', action='append', default=[])
    p.add_argument('--json')
    p.set_defaults(func=headline_axioms)

    p = sub.add_parser('comparator', help='lake comparator with the bundled external kernels, plus a JSON verdict')
    p.add_argument('--config-json', default='comparator.json')
    p.add_argument('--external-kernel', action='append', default=None,
                   help='bundled kernel to add (nanoda, con-ron, con-leche, lean4lean); default nanoda and con-ron')
    p.add_argument('--challenge-glob', action='append', default=None)
    p.add_argument('--challenge-sha256-file')
    p.add_argument('--paranoid', action='store_true')
    p.add_argument('--no-sandbox', action='store_true', help='pass --inadvisably-no-sandbox (local runs on macOS)')
    p.add_argument('--json')
    p.set_defaults(func=comparator)

    p = sub.add_parser('set-default-targets', help="replace lakefile.toml's defaultTargets (in a CI checkout)")
    p.add_argument('target', nargs='+')
    p.set_defaults(func=set_default_targets)

    p = sub.add_parser('vendor-path-deps',
                       help='copy path dependencies outside the package into it, for the sandbox (a CI checkout)')
    p.add_argument('--json')
    p.set_defaults(func=vendor_path_deps)

    p = sub.add_parser('kernel-check', help='lake check (clean sandboxed build, export, kernel replay) with a JSON verdict')
    p.add_argument('--paranoid', action='store_true')
    p.add_argument('--no-sandbox', action='store_true', help='pass --inadvisably-no-sandbox (local runs on macOS)')
    p.add_argument('--log')
    p.add_argument('--json')
    p.set_defaults(func=kernel_check)

    p = sub.add_parser('record', help='write the JSON run record: versions, build-log counts, every result')
    p.add_argument('--out', required=True)
    p.add_argument('--job', default='')
    p.add_argument('--build-log')
    p.add_argument('--result', action='append', default=[], metavar='NAME=FILE')
    p.set_defaults(func=record)


def fill_defaults(a):
    if getattr(a, 'func', None) is comparator:
        a.external_kernel = a.external_kernel if a.external_kernel is not None else ['nanoda', 'con-ron']
        a.challenge_glob = a.challenge_glob or ['Challenge.lean', 'Challenge/**/*.lean']
    return a
