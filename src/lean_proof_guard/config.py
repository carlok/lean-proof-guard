"""Read `lean-proof-guard.toml` and resolve it, for one GitHub event, into the switches the
reusable workflow needs.

    lean-proof-guard config [--config FILE] [--event EVENT] [--changed FILE]... [--github-output FILE]

Prints the resolved settings as JSON; with --github-output, also appends `key=value` lines for the
workflow's job outputs. Unknown keys are an error, so that a typo does not silently disable a check.
"""
import argparse
import fnmatch
import json
import sys
import tomllib
from pathlib import Path

STANDARD_AXIOMS = ['propext', 'Classical.choice', 'Quot.sound']
ALL_EVENTS = ['push', 'pull_request', 'merge_group', 'schedule', 'workflow_dispatch', 'workflow_call']
# Events of the costly jobs (kernel replay with Mathlib, --paranoid): a push (callers restrict it to
# the default branch, i.e. after a merge), a manual run, and a schedule if a caller still has one.
HEAVY_EVENTS = ['push', 'schedule', 'workflow_dispatch']
# On these events a job runs only if a changed file matches its `watch` patterns.
CHANGE_EVENTS = ['push', 'pull_request', 'pull_request_target', 'merge_group']
# fnmatch patterns, tried on the repository-relative path and on the file name (`*` also matches `/`).
DEFAULT_WATCH = ['*.lean', 'lakefile.toml', 'lakefile.lean', 'lean-toolchain', 'lake-manifest.json',
                 'comparator.json', 'lean-proof-guard.toml', '.github/workflows/*']

DEFAULTS = {
    'project': {
        'runner': 'ubuntu-latest',
        'lake_package_directory': '.',
        'allowed_axioms': STANDARD_AXIOMS,
        'watch': DEFAULT_WATCH,     # run on push/PR only when a changed file matches; ["*"]: always
    },
    'env_audit': {
        'enabled': True,
        'events': 'all',
        'roots': [],               # modules to import; required when enabled
        'module_prefixes': [],     # audited modules (default: the roots)
        'exclude_module_prefixes': [],
        'names_files': [],         # files of declaration names to report on
        'headline_audit_file': '',  # a Lean file of `#print axioms` lines (optional)
        'self_test': True,         # prove the audit can fail, on a module built to fail it
        'lean_action_axiom_audit': False,  # also run leanprover-community/axiom-audit via lean-action
        'axiom_audit_root': '',
        'build_args': '',
        'timeout_minutes': 120,
        'watch': 'project',       # or a list of patterns for this job only
    },
    'comparator': {
        'enabled': True,
        'events': 'all',
        'config': 'comparator.json',
        'external_kernels': ['nanoda', 'con-ron'],
        'paranoid': False,
        'challenge_files': ['Challenge.lean', 'Challenge/**/*.lean'],
        'challenge_sha256_file': '',  # optional: `sha256sum` output that must match
        'timeout_minutes': 150,
        'watch': 'project',       # or a list of patterns for this job only
    },
    'kernel_check': {
        'enabled': True,
        'events': 'auto',           # auto: every event without Mathlib, schedule + manual with it
        'paranoid': 'auto',         # auto: never with Mathlib; without it on heavy events and toolchain changes
        'default_targets': [],      # replace lakefile.toml's defaultTargets for this job only
        'swap_gb': 'auto',          # auto: 24 with Mathlib or --paranoid, else 0
        'lean_num_threads': '',     # exported as LEAN_NUM_THREADS when set
        'timeout_minutes': 'auto',  # auto: 355 with Mathlib, 60 without
        'free_disk': 'auto',        # auto: with Mathlib
        'watch': 'project',
    },
    'records': {
        'enabled': True,
        'retention_days': 90,
    },
}


class ConfigError(Exception):
    pass


def load(path):
    p = Path(path)
    raw = tomllib.loads(p.read_text()) if p.exists() else {}
    cfg = {}
    for section, defaults in DEFAULTS.items():
        given = raw.pop(section, {})
        if not isinstance(given, dict):
            raise ConfigError(f'[{section}] must be a table')
        unknown = sorted(set(given) - set(defaults))
        if unknown:
            raise ConfigError(f"unknown key(s) in [{section}]: {', '.join(unknown)}")
        cfg[section] = {**defaults, **given}
    if raw:
        raise ConfigError(f"unknown section(s): {', '.join(sorted(raw))}")
    if cfg['env_audit']['enabled'] and not cfg['env_audit']['roots']:
        raise ConfigError('[env_audit] roots: list the root modules to import (or set enabled = false)')
    for section in ('env_audit', 'comparator', 'kernel_check'):
        ev = cfg[section]['events']
        if not (ev in ('all', 'auto') or (isinstance(ev, list) and all(isinstance(e, str) for e in ev))):
            raise ConfigError(f'[{section}] events: "all", "auto" or a list of event names')
    for section in ('project', 'env_audit', 'comparator', 'kernel_check'):
        w = cfg[section]['watch']
        if not ((section != 'project' and w == 'project') or
                (isinstance(w, list) and all(isinstance(e, str) for e in w))):
            raise ConfigError(f'[{section}] watch: a list of file patterns' +
                              ('' if section == 'project' else ' or "project"'))
    return cfg


def uses_mathlib(package_dir):
    manifest = Path(package_dir) / 'lake-manifest.json'
    try:
        return any(p.get('name') == 'mathlib' for p in json.loads(manifest.read_text()).get('packages', []))
    except (OSError, ValueError):
        return False


def watch_patterns(cfg, section):
    w = cfg[section]['watch']
    w = cfg['project']['watch'] if w == 'project' else w
    extra = [cfg['env_audit']['headline_audit_file'], *cfg['env_audit']['names_files'],
             cfg['comparator']['config'], cfg['comparator']['challenge_sha256_file']]
    return list(w) + [e for e in extra if e]


def matches(path, patterns):
    name = path.rsplit('/', 1)[-1]
    return any(fnmatch.fnmatchcase(path, p) or fnmatch.fnmatchcase(name, p) for p in patterns)


def resolve(cfg, event, changed, package_dir):
    mathlib = uses_mathlib(package_dir)
    # An empty list means the changed files are unknown (no base commit, or it could not be fetched):
    # then every job that the event allows runs.
    gate_on_changes = event in CHANGE_EVENTS and bool(changed)
    pkg = cfg['project']['lake_package_directory'].strip('/')
    # Patterns are relative to the repository root; files of the package also match relative to it.
    rel = [f[len(pkg) + 1:] for f in changed if pkg not in ('', '.') and f.startswith(pkg + '/')]

    def watched(section):
        if not gate_on_changes:
            return True
        pats = watch_patterns(cfg, section)
        return any(matches(f, pats) for f in list(changed) + rel)

    def runs(section):
        c = cfg[section]
        if not c['enabled']:
            return False
        ev = c['events']
        if ev == 'auto':
            ev = HEAVY_EVENTS if mathlib else 'all'
        return (ev == 'all' or event in ev) and watched(section)

    kc = cfg['kernel_check']
    toolchain_changed = any(Path(f).name in ('lean-toolchain', 'lake-manifest.json', 'lakefile.toml', 'lakefile.lean')
                            for f in changed)
    paranoid = kc['paranoid']
    if paranoid == 'auto':
        # With Mathlib, nanoda needs more memory than a hosted runner has, even with 24 GB of swap.
        paranoid = not mathlib and (event in HEAVY_EVENTS or toolchain_changed)
    auto = lambda v, with_m, without: (with_m if mathlib else without) if v == 'auto' else v
    out = {
        'mathlib': mathlib,
        'event': event,
        'runner': cfg['project']['runner'],
        'lake_package_directory': cfg['project']['lake_package_directory'],
        'allowed_axioms': cfg['project']['allowed_axioms'],
        'run_env_audit': runs('env_audit'),
        'run_comparator': runs('comparator'),
        'run_kernel_check': runs('kernel_check'),
        'changed_files': len(changed),
        'gated_on_changes': gate_on_changes,
        'records': bool(cfg['records']['enabled']),
        'retention_days': int(cfg['records']['retention_days']),
        'env_audit': cfg['env_audit'],
        'env_audit_timeout': int(cfg['env_audit']['timeout_minutes']),
        'comparator': cfg['comparator'],
        'comparator_timeout': int(cfg['comparator']['timeout_minutes']),
        'kernel_check': {**kc, 'paranoid': bool(paranoid),
                         'swap_gb': int(auto(kc['swap_gb'], 24, 24 if paranoid else 0)),
                         'free_disk': bool(auto(kc['free_disk'], True, False)),
                         'toolchain_changed': toolchain_changed},
        'kernel_check_timeout': int(auto(kc['timeout_minutes'], 355, 60)),
    }
    return out


def main(argv=None):
    ap = argparse.ArgumentParser(prog='lean-proof-guard config', description=__doc__.split('\n\n')[0])
    ap.add_argument('--config', default='lean-proof-guard.toml')
    ap.add_argument('--event', default='workflow_dispatch')
    ap.add_argument('--changed', action='append', default=[], help='a file changed by the push or PR')
    ap.add_argument('--changed-file', help='a file listing changed files, one per line')
    ap.add_argument('--github-output', help='append key=value lines here (GITHUB_OUTPUT)')
    a = ap.parse_args(argv)
    changed = list(a.changed)
    if a.changed_file and Path(a.changed_file).exists():
        changed += [l.strip() for l in Path(a.changed_file).read_text().splitlines() if l.strip()]
    try:
        cfg = load(a.config)
    except (ConfigError, tomllib.TOMLDecodeError) as e:
        print(f'::error::{a.config}: {e}', file=sys.stderr)
        return 2
    # like the workflow's working directory: relative to the repository root (the current directory)
    pkg = Path(cfg['project']['lake_package_directory'])
    out = resolve(cfg, a.event, changed, pkg)
    print(json.dumps(out, indent=1))
    if a.github_output:
        with open(a.github_output, 'a') as f:
            for k, v in out.items():
                f.write(f'{k}={json.dumps(v) if not isinstance(v, str) else v}\n')
    return 0
