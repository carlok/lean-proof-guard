"""EnvAudit must report exactly the violations planted in EnvAuditNeg.lean, and nothing on the
fixture library. Needs `lake`; skipped without it."""
import shutil
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
FIXTURE = ROOT / 'tests' / 'fixture'
CLI = [sys.executable, '-m', 'lean_proof_guard']
ENV = {'PYTHONPATH': str(ROOT / 'src')}


def run(*args):
    import os
    return subprocess.run([*CLI, *args], cwd=FIXTURE, env={**os.environ, **ENV}, capture_output=True, text=True)


@unittest.skipUnless(shutil.which('lake'), 'lake not installed')
class EnvAuditTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        subprocess.run(['lake', 'build'], cwd=FIXTURE, check=True, capture_output=True)

    def test_selftest_reports_planted_violations(self):
        lean = subprocess.run(['lake', 'env', 'sh', '-c', 'command -v lean'], cwd=FIXTURE,
                              capture_output=True, text=True).stdout.strip()
        r = run('env-audit-selftest', '--lean', lean)
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)

    def test_clean_library_passes(self):
        r = run('env-audit', '--config', '/nonexistent', '--root', 'Fix')
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        self.assertIn('0 violations', r.stdout)

    def test_no_matching_module_is_an_error(self):
        r = run('env-audit', '--config', '/nonexistent', '--root', 'Fix', '--module-prefix', 'Nope')
        self.assertEqual(r.returncode, 2, r.stdout + r.stderr)


if __name__ == '__main__':
    unittest.main()
