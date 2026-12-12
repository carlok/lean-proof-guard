# Changelog

## 0.2.1

- `paranoid = "auto"` is now off for projects with Mathlib: nanoda's replay runs out of memory or
  stack on a hosted runner. An explicit `paranoid = true` still works.
- `swap_gb = "auto"` adds swap to paranoid runs without Mathlib too.
- The run record no longer fails when every job was skipped, for example after a push that only
  changes documentation.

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
