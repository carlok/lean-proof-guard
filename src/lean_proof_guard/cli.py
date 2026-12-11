"""lean-proof-guard: command-line entry points.

    lean-gate ...                          the per-proof gate (same as `lean-proof-guard gate ...`)
    lean-proof-guard config ...            resolve lean-proof-guard.toml for one GitHub event
    lean-proof-guard env-audit ...         audit every declaration of a compiled library
    lean-proof-guard env-audit-selftest    show that the audit rejects a module built to fail it
    lean-proof-guard headline-axioms FILE  check a file of `#print axioms` lines
    lean-proof-guard comparator ...        lake comparator with bundled external kernels
    lean-proof-guard set-default-targets   replace lakefile.toml's defaultTargets (CI checkout only)
    lean-proof-guard kernel-check ...      lake check, with a JSON verdict
    lean-proof-guard record ...            JSON run record with exact versions
"""
import argparse
import sys

from . import __version__, ci, config, gate


def gate_main():
    return gate.main()


def main(argv=None):
    argv = sys.argv[1:] if argv is None else argv
    if argv and argv[0] == 'gate':
        return gate.main(argv[1:])
    if argv and argv[0] == 'config':
        return config.main(argv[1:])
    ap = argparse.ArgumentParser(prog='lean-proof-guard', description=__doc__.split('\n\n')[0],
                                 formatter_class=argparse.RawDescriptionHelpFormatter, epilog=__doc__)
    ap.add_argument('--version', action='version', version=f'lean-proof-guard {__version__}')
    sub = ap.add_subparsers(dest='command')
    sub.add_parser('gate', help='the per-proof gate (see lean-gate --help)')
    sub.add_parser('config', help='resolve lean-proof-guard.toml (see lean-proof-guard config --help)')
    ci.add_parsers(sub)
    a = ap.parse_args(argv)
    if not getattr(a, 'func', None):
        ap.print_help()
        return 2
    return a.func(ci.fill_defaults(a))
