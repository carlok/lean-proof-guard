"""vendor-path-deps: a path dependency outside the package is copied into it, without .git, .lake
or the package itself, and required with copy = true; one inside the package is left alone."""
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CLI = [sys.executable, '-m', 'lean_proof_guard', 'vendor-path-deps']
ENV = {**os.environ, 'PYTHONPATH': str(ROOT / 'src')}

LAKEFILE = '''name = "pkg"

[[require]]
name = "lib"
path = "../.."

[[require]]
name = "local"
path = "vendor/local"

[[lean_lib]]
name = "Solution"
'''


def manifest(*entries):
    return json.dumps({'version': '1.3.0', 'packagesDir': '.lake/packages', 'packages': list(entries)})


class VendorPathDeps(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.repo = Path(self.tmp.name) / 'repo'
        self.pkg = self.repo / 'palomar' / 'theorem1'
        for p in ('Lib', '.git/objects', '.lake/build', 'palomar/theorem2/.lake', 'palomar/theorem1/vendor/local'):
            (self.repo / p).mkdir(parents=True)
        (self.repo / 'lakefile.toml').write_text('name = "lib"\n')
        (self.repo / 'Lib' / 'A.lean').write_text('def a := 1\n')
        (self.repo / '.git' / 'HEAD').write_text('ref\n')
        (self.repo / '.lake' / 'build' / 'x.olean').write_text('x')
        (self.repo / 'palomar' / 'theorem2' / 'Challenge.lean').write_text('-- other package\n')
        (self.pkg / 'lakefile.toml').write_text(LAKEFILE)
        (self.pkg / 'lake-manifest.json').write_text(manifest(
            {'type': 'path', 'name': 'lib', 'dir': '../..', 'inherited': False, 'copy': False},
            {'type': 'path', 'name': 'local', 'dir': 'vendor/local', 'inherited': False},
            {'type': 'git', 'name': 'mathlib', 'url': 'u', 'rev': 'r', 'inherited': True}))

    def tearDown(self):
        self.tmp.cleanup()

    def run_cli(self):
        return subprocess.run([*CLI, '--json', 'out.json'], cwd=self.pkg, env=ENV,
                              capture_output=True, text=True)

    def test_copy_and_rewrite(self):
        r = self.run_cli()
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        dst = self.pkg / '.lake' / 'packages' / 'lib'
        self.assertTrue((dst / 'Lib' / 'A.lean').exists())
        self.assertTrue((dst / 'palomar' / 'theorem2' / 'Challenge.lean').exists())
        self.assertFalse((dst / '.git').exists())
        self.assertFalse((dst / '.lake').exists())
        self.assertFalse((dst / 'palomar' / 'theorem2' / '.lake').exists())
        self.assertFalse((dst / 'palomar' / 'theorem1').exists())
        text = (self.pkg / 'lakefile.toml').read_text()
        self.assertIn('name = "lib"\npath = "../.."\ncopy = true\n', text)
        self.assertNotIn('vendor/local"\ncopy', text)
        m = json.loads((self.pkg / 'lake-manifest.json').read_text())
        by = {e['name']: e for e in m['packages']}
        self.assertTrue(by['lib']['copy'])
        self.assertEqual(by['lib']['dir'], '../..')
        self.assertNotIn('copy', by['local'])
        report = json.loads((self.pkg / 'out.json').read_text())
        self.assertEqual([d['vendored'] for d in report['dependencies']], [True, False])

    def test_idempotent(self):
        self.assertEqual(self.run_cli().returncode, 0)
        first = (self.pkg / 'lakefile.toml').read_text()
        self.assertEqual(self.run_cli().returncode, 0)
        self.assertEqual((self.pkg / 'lakefile.toml').read_text(), first)
        self.assertEqual(first.count('copy = true'), 1)

    def test_no_path_dependencies(self):
        (self.pkg / 'lake-manifest.json').write_text(manifest())
        r = self.run_cli()
        self.assertEqual(r.returncode, 0)
        self.assertIn('no path dependencies', r.stdout)
        self.assertEqual((self.pkg / 'lakefile.toml').read_text(), LAKEFILE)

    def test_lakefile_lean_is_refused(self):
        (self.pkg / 'lakefile.toml').unlink()
        (self.pkg / 'lakefile.lean').write_text('import Lake\n')
        r = self.run_cli()
        self.assertEqual(r.returncode, 1)
        self.assertIn('lakefile.lean', r.stdout)


if __name__ == '__main__':
    unittest.main()
