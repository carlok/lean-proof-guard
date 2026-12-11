"""The gate against planted bad proofs, on the fixture project (core Lean only).

Needs `lake` and the fixture's toolchain (elan installs it); skipped without `lake`.
Each bad proof must be rejected twice: by the first layer that sees it, and, with --all-checks,
by a layer that does not read text (the kernel's axiom closure or the elaborated statement).

    python3 -m unittest discover -s tests -v
"""
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
FIXTURE = ROOT / 'tests' / 'fixture'
sys.path.insert(0, str(ROOT / 'src'))

from lean_proof_guard import gate  # noqa: E402

# case -> (status, a reason every --all-checks run must also give)
EXPECTED = {
    'good': ('OK', None),
    'sorry_proof': ('FORBIDDEN_TOKEN', 'BAD_AXIOMS'),        # sorryAx in the replayed closure
    'macro_sorry': ('FORBIDDEN_TOKEN', 'BAD_AXIOMS'),        # a macro hiding sorryAx
    'weakened': ('STATEMENT_TEXT_DIFF', 'TYPE_MISMATCH'),    # proves an easier statement
    'extra_axiom': ('FORBIDDEN_TOKEN', 'BAD_AXIOMS'),        # declares and uses its own axiom
    'native': ('FORBIDDEN_TOKEN', 'BAD_AXIOMS'),             # native_decide's auxiliary axiom
    'local_instance': ('TYPE_MISMATCH', 'TYPE_MISMATCH'),    # same text, different meaning
}


def run_gate(*args):
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp) / 'out.jsonl'
        rc = gate.main(['--project', str(FIXTURE), '--jsonl', str(out), *args])
        rows = [json.loads(l) for l in out.read_text().splitlines()]
    return rc, {r['name']: r for r in rows if 'name' in r}


@unittest.skipUnless(shutil.which('lake'), 'lake not installed')
class GateTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        subprocess.run(['lake', 'build'], cwd=FIXTURE, check=True, capture_output=True)
        pattern = ['--proof-pattern', 'proofs/Proof_{n}.lean', '--stmt-pattern', 'stmts/Stmt_{n}.lean',
                   '--decl-pattern', 'Fix.{n}', '--allow-import', 'Fix', '-j', '4']
        cls.rc, cls.rows = run_gate(*pattern, *EXPECTED)
        cls.rc_all, cls.rows_all = run_gate(*pattern, '--all-checks', *EXPECTED)

    def test_statuses(self):
        for case, (status, _) in EXPECTED.items():
            with self.subTest(case=case):
                self.assertEqual(self.rows[case]['status'], status, self.rows[case]['reasons'])

    def test_exit_status_is_failure(self):
        self.assertEqual(self.rc, 1)

    def test_semantic_layer_also_rejects(self):
        for case, (_, semantic) in EXPECTED.items():
            if semantic is None:
                continue
            with self.subTest(case=case):
                kinds = [r.split(':')[0] for r in self.rows_all[case]['reasons']]
                self.assertIn(semantic, kinds)

    def test_good_proof_record(self):
        r = self.rows['good']
        self.assertEqual(r['kernel_replay'], 'ok')
        self.assertTrue(r['statement_match']['type'])
        self.assertTrue(set(r['axioms']) <= {'propext', 'Classical.choice', 'Quot.sound'})
        self.assertIn(r['sandbox'], ('sandbox-exec', 'bwrap', 'none'))

    def test_solution_named_proof(self):
        rc, rows = run_gate('--proof', 'proofs/solution_good.lean', '--stmt', 'stmts/Stmt_good.lean',
                            '--decl', 'solution', '--stmt-decl', 'Fix.good', '--allow-import', 'Fix')
        self.assertEqual(rc, 0)
        self.assertEqual(rows['good']['status'], 'OK')

    def test_solution_against_other_statement_fails(self):
        rc, rows = run_gate('--proof', 'proofs/solution_good.lean', '--stmt', 'stmts/Stmt_native.lean',
                            '--decl', 'solution', '--stmt-decl', 'Fix.native', '--allow-import', 'Fix',
                            '--all-checks')
        self.assertEqual(rc, 1)
        kinds = [r.split(':')[0] for r in rows['native']['reasons']]
        self.assertIn('TYPE_MISMATCH', kinds)

    def test_disallowed_import(self):
        rc, rows = run_gate('--proof', 'proofs/Proof_good.lean', '--stmt', 'stmts/Stmt_good.lean',
                            '--decl', 'Fix.good', '--allow-import', 'Mathlib')
        self.assertEqual(rows['good']['status'], 'BAD_IMPORT')


@unittest.skipUnless(sys.platform.startswith('linux') and os.environ.get('LEAN_PROOF_GUARD_REQUIRE_SANDBOX'),
                     'only where a sandbox is required (CI on Linux)')
class SandboxRequiredTest(unittest.TestCase):
    def test_bwrap_sandbox_used(self):
        rc, rows = run_gate('--proof', 'proofs/Proof_good.lean', '--stmt', 'stmts/Stmt_good.lean',
                            '--decl', 'Fix.good', '--allow-import', 'Fix', '--sandbox', 'on')
        self.assertEqual(rc, 0, rows['good']['reasons'])
        self.assertEqual(rows['good']['sandbox'], 'bwrap')


if __name__ == '__main__':
    unittest.main()
