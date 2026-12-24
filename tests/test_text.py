"""The gate's text pre-checks and the config resolver. No Lean needed."""
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / 'src'))

from lean_proof_guard import config, gate  # noqa: E402


class StripTest(unittest.TestCase):
    def test_comments_and_strings_are_blanked(self):
        text = 'theorem t : True := trivial -- sorry\n/- native_decide /- nested sorry -/ -/\ndef s := "sorry"\n'
        self.assertEqual(gate.scan_tokens(text), [])

    def test_tokens_found_with_lines(self):
        hits = gate.scan_tokens('theorem t : True := by\n  sorry\n')
        self.assertEqual(hits, ['sorry (line 2)'])

    def test_metaprogramming_commands(self):
        for src in ('macro "x" : tactic => `(tactic| rfl)', 'syntax "x" : term', 'elab "x" : tactic => pure ()',
                    'local macro_rules | `(x) => `(1)', '@[simp] initialize foo : Nat ← pure 0'):
            with self.subTest(src=src):
                self.assertTrue(gate.scan_tokens(src + '\n'), src)

    def test_import_lean_and_eval(self):
        self.assertTrue(gate.scan_tokens('import Lean.Elab\n'))
        self.assertTrue(gate.scan_tokens('#eval 1\n'))
        self.assertEqual(gate.scan_tokens('import LeanCopilot\n'), [])

    def test_identifiers_containing_tokens_are_fine(self):
        self.assertEqual(gate.scan_tokens('theorem sorry_free : True := trivial\ndef unsafeness := 1\n'), [])

    def test_text_signature_ignores_name(self):
        a = gate.text_signature('theorem solution (n : Nat) :\n  n = n := rfl', 'solution')
        b = gate.text_signature('theorem Ns.node (n : Nat) : n = n := by\n  sorry', 'node')
        self.assertEqual(a, b)


class ConfigTest(unittest.TestCase):
    def write(self, text):
        d = tempfile.mkdtemp()
        p = Path(d) / 'lean-proof-guard.toml'
        p.write_text(text)
        return p

    def test_unknown_key_is_an_error(self):
        p = self.write('[env_audit]\nroots = ["A"]\nrootz = ["B"]\n')
        with self.assertRaises(config.ConfigError):
            config.load(p)

    def test_roots_required(self):
        with self.assertRaises(config.ConfigError):
            config.load(self.write(''))

    def test_heavy_jobs_default_to_schedule_with_mathlib(self):
        p = self.write('[env_audit]\nroots = ["A"]\n')
        (p.parent / 'lake-manifest.json').write_text('{"packages": [{"name": "mathlib"}]}')
        cfg = config.load(p)
        pr = config.resolve(cfg, 'pull_request', [], p.parent)
        self.assertFalse(pr['run_kernel_check'])
        self.assertTrue(pr['run_env_audit'])
        self.assertEqual(pr['kernel_check']['swap_gb'], 24)
        weekly = config.resolve(cfg, 'schedule', [], p.parent)
        self.assertTrue(weekly['run_kernel_check'])
        self.assertFalse(weekly['kernel_check']['paranoid'])

    def test_no_mathlib_runs_everything(self):
        p = self.write('[env_audit]\nroots = ["A"]\n')
        (p.parent / 'lake-manifest.json').write_text('{"packages": []}')
        pr = config.resolve(config.load(p), 'pull_request', [], p.parent)
        self.assertTrue(pr['run_kernel_check'])
        self.assertFalse(pr['kernel_check']['paranoid'])
        self.assertEqual(pr['kernel_check_timeout'], 60)

    def test_toolchain_change_turns_paranoid_on(self):
        p = self.write('[env_audit]\nroots = ["A"]\n')
        pr = config.resolve(config.load(p), 'pull_request', ['lean-toolchain'], p.parent)
        self.assertTrue(pr['kernel_check']['paranoid'])

    def test_switch_off(self):
        p = self.write('[env_audit]\nenabled = false\n[comparator]\nenabled = false\n[kernel_check]\nevents = ["schedule"]\n')
        r = config.resolve(config.load(p), 'push', [], p.parent)
        self.assertEqual((r['run_env_audit'], r['run_comparator'], r['run_kernel_check']), (False, False, False))


class AxiomReportTest(unittest.TestCase):
    def test_primed_name(self):
        m = gate.AXIOM_RX.search("'Foo.bar'' depends on axioms: [propext, Quot.sound]")
        self.assertEqual(m.group('decl'), "Foo.bar'")
        self.assertEqual(m.group('axs'), 'propext, Quot.sound')

    def test_plain_name(self):
        m = gate.AXIOM_RX.search("'Foo.bar' does not depend on any axioms")
        self.assertEqual(m.group('decl'), 'Foo.bar')


if __name__ == '__main__':
    unittest.main()

