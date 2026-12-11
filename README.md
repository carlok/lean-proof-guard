# lean-proof-guard

Checks for Lean 4 projects whose proofs are written by agents that nobody reads line by line.
It answers two questions: *does this prove exactly the statement a human approved?* and
*is it really proved, with standard axioms only?*

There are two parts:

1. **`lean-gate`**, a command-line gate for single proof files. It checks an agent-written proof
   against a frozen statement file, locally, in seconds. Use it before a proof enters a library.
2. **A reusable GitHub workflow** that runs a project's checks on every push, PR or schedule. One
   `lean-proof-guard.toml` in the project configures it.

Most of the hard work is done by the Lean FRO's own tools, which this repository only wraps and
configures: [`lean-action`](https://github.com/leanprover/lean-action),
[`lake comparator`](https://lean-lang.org/doc/reference/latest/ValidatingProofs/),
`lake check`, and the bundled exporter
[`lean4export`](https://github.com/leanprover/lean4export) with the external kernels (nanoda,
con-ron, lean4lean, con-leche). Optionally it also runs
[`axiom-audit`](https://github.com/leanprover-community/axiom-audit) from leanprover-community
through lean-action. What is added here: the per-file gate, a whole-library environment audit,
and one configuration file for all of it.

**Who wrote it.** Claude agents (Claude Code, Anthropic) wrote the code, the tests and this README
for [carlok](https://github.com/carlok). It was extracted from the verification pipeline of
[diaz-modulus-lean](https://github.com/carlok/diaz-modulus-lean), where its pieces were first used.
This packaged form has so far been tried on one other project (see
[Pilot](#pilot-magma-1518-obstruction-lean)). It is young software, so read what a pass means
below before relying on one.

## Adopting it (about 15 minutes)

Requirements: a Lake project with `lakefile.toml` and `lake-manifest.json`, GitHub Actions on
Linux. The comparator and kernel-check jobs need Lean **v4.35.0 or later** (the toolchain must
bundle `leanexport`, `nanoda_bin` and `con-ron`); the environment audit and the gate also run on
older toolchains.

1. Add `lean-proof-guard.toml` at the repository root. The smallest one:
   ```toml
   [env_audit]
   roots = ["MyLib"]
   ```
   Every key, with its default and meaning, is in
   [`examples/lean-proof-guard.toml`](examples/lean-proof-guard.toml). Turn off what you do not
   have: `[comparator] enabled = false` without a `Challenge.lean`.
2. Add `.github/workflows/lean-proof-guard.yml` from
   [`examples/lean-proof-guard.yml`](examples/lean-proof-guard.yml) and put one commit SHA of this
   repository in both places:
   ```yaml
   jobs:
     guard:
       uses: carlok/lean-proof-guard/.github/workflows/guard.yml@<SHA>
       with:
         guard_ref: <SHA>
   ```
   The SHA appears twice because a called workflow cannot see which commit it was called at, and
   it needs the same commit's scripts.
3. Open a PR. A new workflow file can only be started by hand once it is on the default branch, so
   the PR is how to run it the first time.

For agents, locally:

```bash
uvx --from git+https://github.com/carlok/lean-proof-guard@<SHA> lean-gate --help
```

## The gate (`lean-gate`)

```bash
lean-gate --project . \
  --proof-pattern 'work/Proof_{n}.lean' --stmt-pattern 'stmts/Stmt_{n}.lean' \
  --decl-pattern 'MyLib.{n}' --allow-import Mathlib --allow-import MyLib \
  --lean-option autoImplicit=false -j 2 --jsonl gate.jsonl  node1 node2
```

For each node it runs these checks in order. The first failure gives the status, and
`--all-checks` runs every check anyway.

| Status | Check |
|---|---|
| `FORBIDDEN_TOKEN` | a fast text scan, with comments and strings removed, for `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `extern`, `implemented_by`, `debug.*`, `macro`/`syntax`/`elab` and the other metaprogramming commands, `#eval`, `run_cmd`, `import Lean`, … |
| `STATEMENT_TEXT_DIFF` | the theorem header, compared as text with the statement file's. This is a secondary check only. |
| `COMPILE_ERROR` | the proof is copied to a temporary directory outside the project and compiled with the project's toolchain, in a scrubbed environment and a sandbox. It must give exit status 0 and no error diagnostic (`lean --json`). |
| `KERNEL_REJECTED` | a separate checker (`lean --run`) reads the compiled `.olean` as data and replays every declaration through the kernel. It never runs the submitted code. |
| `NOT_A_THEOREM`, `TYPE_MISMATCH` | the statement file is elaborated on its own imports, and the two elaborated types are compared term by term (binder annotations included), together with every constant that either file declares itself |
| `BAD_AXIOMS`, `BAD_IMPORT`, `AXIOM_REPORT_MISMATCH` | the axiom closure, computed by walking the replayed declarations, must lie within the allowed set. Imports must be on the allow-list. `#print axioms` must agree with the walk. |
| `WARNINGS` | only with `--wfail` |

The status comes from exit codes and structured diagnostics, never from grepping compiler output.
Exit status 0 means every node passed. `--json-dir` and `--jsonl` write a verdict per node that
includes the proof's sha256, the axioms, the Lean version and the sandbox used.

Variants:
- If the proof names its theorem `solution` and the statement names it `MyLib.<node>`, use
  `--decl-pattern solution --stmt-decl-pattern 'MyLib.{n}'`.
- Statements of other nodes, imported as `sorry` stubs, are leaves of the axiom walk:
  `--stub-module-prefix MyLib.Stubs.`. With `--no-stubs` they are not allowed.

**Sandbox.** On macOS the gate uses `sandbox-exec`: no network, no writes outside the temporary
directory, and no reads under `$HOME` except the toolchain and `LEAN_PATH`. On Linux it uses
`bwrap`: the file system is read-only, `$HOME` and `/tmp` are hidden, the toolchain and
`LEAN_PATH` are bound back read-only, and every namespace (network included) is unshared. Ubuntu
24.04 needs `sudo sysctl -w kernel.apparmor_restrict_unprivileged_userns=0` for that. If no
sandbox works, `--sandbox auto` (the default) **runs without one** and says `sandbox off` in the
summary and `"sandbox": "none"` in the JSON. Use `--sandbox on` to fail instead. There is no
sandbox on Windows.

The gate is one file of Python standard library (`src/lean_proof_guard/gate.py`) with the checker
embedded. It can also be copied and run as `python3 gate.py`.

## The CI jobs

Each job can be switched off, or limited to some events, in the toml. Every job writes JSON
verdicts and a record of the exact versions used (commit, toolchain, `lean --version`, every
manifest package and its revision, the runner image). The record is uploaded as an artefact
named `lean-proof-guard-<job>`.

- **env-audit.** Builds with lean-action, then runs `EnvAudit.lean` on the compiled environment.
  Every declaration of the audited modules (auxiliary and private ones included) fails if it is
  an axiom, mentions `sorryAx`, a non-allowed axiom or the compiler-trust constants behind
  `native_decide`, or is `unsafe`, `partial`, `opaque`, `@[implemented_by]` or `@[extern]`. The
  axiom closure is computed from the bodies, because since Lean 4.35 `#print axioms` reads
  per-module summaries. The scope is set by module, not by namespace: a file can declare names in
  any namespace, but it cannot choose the module they land in. On every run a self-test compiles
  a module built to fail and requires exactly its 13 planted violations, so a silent audit has
  been shown able to fail. Options: a file of `#print axioms` lines for headline theorems, and
  leanprover-community's `axiom-audit` as a second audit.
- **comparator.** Runs `lake comparator` against `comparator.json`. Each listed theorem must have
  exactly the pinned statement in `Challenge.lean`, use only the permitted axioms, and be
  accepted by Lean's kernel and the bundled external kernels (nanoda and con-ron by default).
  The project is built inside comparator's bubblewrap sandbox. The sha256 of every challenge file
  goes into the record; `challenge_sha256_file` can require that they match a committed list.
- **kernel-check.** Runs `lake check`: a clean build of the default targets, an export and a
  kernel replay, all in a sandbox, failing on any non-standard axiom. `--paranoid` adds
  `leanchecker-paranoid`, lean4lean, nanoda, con-leche and con-ron. Nothing of the project is
  restored from a cache. For a project with Mathlib it defaults to weekly and manual runs, with
  24 GB of swap and a memory log, because the replay is large (see Traps).
- **records.** Collects the job records into one `lean-proof-guard-run.json` and writes a table
  to the run's summary page.

## What a pass means, and what it does not

A pass of all three jobs means: the library builds, no audited declaration uses `sorry`, a
non-allowed axiom or compiler trust, the pinned statements are proved exactly as written, and a
clean build was accepted by Lean's kernel (and by the external kernels, where enabled).

It does **not** mean that:
- the pinned statements say what you meant. A human still has to read `Challenge.lean` (and the
  frozen statement files the gate uses);
- code outside the audited modules is clean. Excluded modules are excluded;
- the gate's sandbox is a security boundary against a determined attacker. It narrows what a
  compile can reach and does nothing more. On Linux without working `bwrap`, it is off;
- the Lean kernel is bug-free. `--paranoid` runs independent kernels for that reason.

## Traps

1. **`lake check` builds the default targets.** If they include a `Challenge` with `sorry`, the
   check fails on `sorryAx`. List the targets in `[kernel_check] default_targets`; the lakefile
   is rewritten in the CI checkout only. Only `lakefile.toml` is supported for this.
2. **Mathlib projects and memory.** On diaz-modulus-lean (Mathlib, about 770 modules) the first
   `lake check` run lost its runner after about 4 hours, most likely to memory (16 GB, no swap).
   `lake check` has no option to limit its jobs. The workflow adds swap and logs memory once a
   minute, and you can set `lean_num_threads`. Whether that is enough for a Mathlib project is
   not settled yet (see the CHANGELOG).
3. **Comparator and file layout.** Lean names an auxiliary proof after the first definition in
   the same file that needs it. A one-file `Challenge.lean` therefore differs from a library that
   spreads the same definitions over several files. Mirror the library's file split in the
   challenge files. Moving a pinned definition to another file breaks the comparator, even though
   nothing changed in meaning.
4. **Toolchain bumps.** The export format must match the compiler, so `lake comparator` and
   `lake check` always use the toolchain's own `leanexport`. A project that pins `lean4export` in
   its manifest must bump that pin with the toolchain.
5. **`native_decide`** creates a private auxiliary axiom whose name changes between versions. An
   allow-list of three axioms rejects it; a deny-list of known bad names would not.
6. **New workflows** can only be run by hand from the default branch. Open a PR to run one.
7. **macOS has no bubblewrap.** Locally, `lean-proof-guard comparator --no-sandbox` and
   `lean-proof-guard kernel-check --no-sandbox` pass `--inadvisably-no-sandbox`; the sandboxed
   runs happen in CI.

## Other commands

`lean-proof-guard <command> --help` explains each one. The workflow uses these, and they also
run locally from a project root:

```
lean-proof-guard config --event pull_request      # the resolved toml, as JSON
lean-proof-guard env-audit --json env-audit.json  # reads [env_audit] from lean-proof-guard.toml
lean-proof-guard env-audit-selftest
lean-proof-guard headline-axioms scripts/Audit.lean
lean-proof-guard comparator --no-sandbox --json comparator.json
lean-proof-guard kernel-check --no-sandbox --json lake-check.json
lean-proof-guard record --out verification.json --result env_audit=env-audit.json
```

## Pilot: magma-1518-obstruction-lean

*Filled in after the pilot run; see the CHANGELOG.*

## Moving diaz-modulus-lean over

*Filled in after the pilot run.*

## Tests

```bash
python3 -m unittest discover -s tests -v
```

`tests/fixture` is a small core-Lean project. The gate must accept one good proof and reject a
`sorry`, a macro that hides `sorryAx`, a weakened statement, a proof that declares its own axiom,
`native_decide`, and a local instance that keeps the theorem's text identical while changing its
meaning. Each bad proof is rejected twice: by the first check that sees it, and, with
`--all-checks`, by a check that does not read text (the kernel's axiom closure or the elaborated
type). CI runs the tests on Linux with the `bwrap` sandbox required, and runs the reusable
workflow on the fixture.

## Licence

Apache License 2.0, see [LICENSE](LICENSE).
