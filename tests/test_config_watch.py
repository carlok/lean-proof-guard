"""Which jobs run for an event and a list of changed files: `watch`, and the costly jobs on push."""
import json
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / 'src'))
from lean_proof_guard.config import ConfigError, load, resolve  # noqa: E402

MATHLIB = {'packages': [{'type': 'git', 'name': 'mathlib'}]}


def resolved(toml, event, changed, manifest=None, pkg='.'):
    with tempfile.TemporaryDirectory() as d:
        cfg_path = Path(d) / 'lean-proof-guard.toml'
        cfg_path.write_text(toml)
        pkg_dir = Path(d) / pkg
        pkg_dir.mkdir(parents=True, exist_ok=True)
        if manifest is not None:
            (pkg_dir / 'lake-manifest.json').write_text(json.dumps(manifest))
        return resolve(load(cfg_path), event, changed, pkg_dir)


BASIC = '[env_audit]\nroots = ["Lib"]\n'
RUNS = ('run_env_audit', 'run_comparator', 'run_kernel_check')


class Watch(unittest.TestCase):
    def runs(self, out):
        return tuple(out[k] for k in RUNS)

    def test_docs_only_change_runs_nothing(self):
        for ev in ('pull_request', 'push'):
            out = resolved(BASIC, ev, ['README.md', 'docs/a.md'], MATHLIB)
            self.assertEqual(self.runs(out), (False, False, False), ev)
            self.assertTrue(out['gated_on_changes'])

    def test_lean_change_on_pr_skips_kernel_check_with_mathlib(self):
        out = resolved(BASIC, 'pull_request', ['Lib/A.lean'], MATHLIB)
        self.assertEqual(self.runs(out), (True, True, False))

    def test_lean_change_on_push_runs_everything(self):
        out = resolved(BASIC, 'push', ['Lib/A.lean'], MATHLIB)
        self.assertEqual(self.runs(out), (True, True, True))
        self.assertFalse(out['kernel_check']['paranoid'])

    def test_paranoid_auto_and_explicit(self):
        plain = resolved(BASIC, 'push', ['Lib/A.lean'], {'packages': []})['kernel_check']
        self.assertEqual((plain['paranoid'], plain['swap_gb']), (True, 24))
        forced = resolved(BASIC + '[kernel_check]\nparanoid = true\n', 'push', ['Lib/A.lean'], MATHLIB)
        self.assertTrue(forced['kernel_check']['paranoid'])

    def test_unknown_changes_run(self):
        out = resolved(BASIC, 'push', [], MATHLIB)
        self.assertEqual(self.runs(out), (True, True, True))
        self.assertFalse(out['gated_on_changes'])

    def test_manual_run_ignores_watch(self):
        out = resolved(BASIC, 'workflow_dispatch', ['README.md'], MATHLIB)
        self.assertEqual(self.runs(out), (True, True, True))

    def test_without_mathlib_kernel_check_runs_on_pr(self):
        out = resolved(BASIC, 'pull_request', ['Lib/A.lean'], {'packages': []})
        self.assertEqual(self.runs(out), (True, True, True))
        self.assertFalse(out['kernel_check']['paranoid'])

    def test_package_relative_files_and_config_files(self):
        toml = ('[project]\nlake_package_directory = "palomar/theorem1"\n' + BASIC +
                '[comparator]\nchallenge_sha256_file = "challenge.sha256"\n')
        for f in ('palomar/theorem1/comparator.json', 'palomar/theorem1/challenge.sha256',
                  'palomar/theorem1/lakefile.toml', 'lean/X.lean'):
            out = resolved(toml, 'pull_request', [f], MATHLIB, pkg='palomar/theorem1')
            self.assertTrue(out['run_comparator'], f)

    def test_names_files_are_watched(self):
        toml = '[env_audit]\nroots = ["Lib"]\nnames_files = ["scripts/ledger-names.txt"]\n'
        out = resolved(toml, 'pull_request', ['scripts/ledger-names.txt'], MATHLIB)
        self.assertTrue(out['run_env_audit'])

    def test_per_job_watch(self):
        toml = '[env_audit]\nroots = ["Lib"]\nwatch = ["*.lean", "blueprint/*"]\n'
        out = resolved(toml, 'push', ['blueprint/content.tex'], MATHLIB)
        self.assertEqual(self.runs(out), (True, False, False))

    def test_watch_everything(self):
        toml = '[project]\nwatch = ["*"]\n' + BASIC
        out = resolved(toml, 'pull_request', ['README.md'], {'packages': []})
        self.assertEqual(self.runs(out), (True, True, True))

    def test_bad_watch_is_an_error(self):
        with self.assertRaises(ConfigError):
            resolved('[project]\nwatch = "project"\n' + BASIC, 'push', [])
        with self.assertRaises(ConfigError):
            resolved('[env_audit]\nroots = ["Lib"]\nwatch = "*.lean"\n', 'push', [])


if __name__ == '__main__':
    unittest.main()
