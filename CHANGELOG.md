# Changelog

## Unreleased

- Declarations whose names contain an apostrophe, such as `theorem_D'`, no longer fail with
  `NO_AXIOM_REPORT`: Lean quotes the name in the `#print axioms` report, and the pattern now allows
  the quote inside it.

## 0.2.2

- The environment audit no longer reports the constructor index `I.ctorIdx` that Lean v4.36+
  generates for every inductive type with several constructors, with
  `@[implemented_by I.ctorIdx._impl]` and an unsafe `I.ctorIdx._impl`. Any project with such an
  enumeration failed the audit on v4.36. The pair is accepted only in the shape Lean writes
  (`I` an inductive type of the same module, `_impl` exactly `getObjTagNat x`) and is listed under
  `compiler_ctor_idx_auxiliaries` in the JSON report. A forged pair with the same names is still
  reported, and the self-test plants one.
- Tested on Lean v4.37.0: the test projects now pin it, and the unit tests run on v4.36.0 and
  v4.37.0. No code change was needed. Lake 4.37 adds `--json` to `lake check` and
  `lake comparator`; the guard still reads their text output.

## 0.2.1

- `paranoid = "auto"` is now off for projects with Mathlib: nanoda's replay runs out of memory or
  stack on a hosted runner. An explicit `paranoid = true` still works.
- `swap_gb = "auto"` adds swap to paranoid runs without Mathlib too.
- The run record no longer fails when every job was skipped, for example after a push that only
  changes documentation.

## 0.2.0

- Path dependencies: a package that requires a library outside itself (`path = "../.."`) failed
  in the sandboxes of `lake comparator` and `lake check` with "configuration file not found". The
  new `vendor-path-deps` step copies each such dependency into `.lake/packages/<name>` in the CI
  checkout and marks it `copy = true`, so Lake builds the copy inside the sandbox. New test
  package `tests/pathdep` and CI job.
- Jobs run only on changes: new `watch` patterns in `[project]`, overridable per job. On push,
  pull request and merge queue a job runs only if a changed file matches (Lean files, lakefiles,
  toolchain, manifest, `comparator.json`, the configuration and workflows by default). Manual runs
  always run everything.
- With Mathlib, the kernel replay and `--paranoid` run on pushes (callers limit them to the main
  branch) and by hand instead of on a weekly schedule, so callers need no cron.
- The reusable workflow exposes `run_env_audit`, `run_comparator` and `run_kernel_check` as
  outputs.

## 0.1.0 (unreleased)

First version, extracted from the verification pipeline of diaz-modulus-lean.

- `lean-gate`: the per-proof gate, generalised from that project. It adds a `bwrap` sandbox on
  Linux; without one it runs and says so. Its version is now the package version.
- `EnvAudit.lean`: several roots, audited module prefixes, excluded prefixes and an allowed-axiom
  list replace the single hard-coded root. A self-test on a module built to fail runs in CI.
- `lean-proof-guard` commands: `config`, `env-audit`, `env-audit-selftest`, `headline-axioms`,
  `comparator`, `set-default-targets`, `kernel-check`, `record`.
- Reusable workflow `guard.yml` with the jobs env-audit, comparator, kernel-check and records,
  configured by `lean-proof-guard.toml`. Actions pinned by commit: checkout v7.0.1, lean-action
  v1.7.1, upload-artifact v7.0.2, download-artifact v8.0.2.
- Tests: planted bad proofs (sorry, macro, weakened statement, extra axiom, native_decide,
  meaning-changing local instance), text pre-checks, configuration.

Pilot: carlok/magma-1518-obstruction-lean PR #1, all jobs passed in 4 min 21 s (README, "Pilot").

Open: whether swap is enough for `lake check` on a Mathlib project with hundreds of modules is not
settled yet.
