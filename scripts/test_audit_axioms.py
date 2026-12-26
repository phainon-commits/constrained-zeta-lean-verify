"""Run audit regressions with an explicit scratch directory and the Lean 4.33.1 executable."""

import argparse
import contextlib
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from verify_all import audit_axioms, check_source, check_sources, check_replay


class ReportTests(unittest.TestCase):
    def test_exact_replay_inventory(self):
        check_replay("replaying A.B\nreplaying A", {"A", "A.B"})
        for invalid in ("", "replaying A", "replaying A\nreplaying A", "replaying A\nreplaying C"):
            with self.assertRaisesRegex(SystemExit, "Replay inventory"):
                check_replay(invalid, {"A", "A.B"})

    @patch("verify_all.subprocess.run")
    def test_missing_output_and_incomplete_inventories_fail_closed(self, run):
        good_declaration = {"name": "clean'", "kind": "theorem", "axioms": []}
        modules = [
            {"name": "Fixture", "count": 1, "declarations": [good_declaration]},
            {"name": "Fixture.Leaf", "count": 0, "declarations": []},
        ]
        report = {"importedModules": ["Fixture", "Fixture.Leaf"], "modules": modules}
        expected = {"Fixture", "Fixture.Leaf"}
        run.return_value = subprocess.CompletedProcess([], 0, json.dumps(report), "")
        self.assertEqual(audit_axioms(["Fixture"], expected), 1)
        invalid_outputs = {
            "empty output": "",
            "truncated JSON": json.dumps(report)[:-1],
            "missing imported source": json.dumps({**report, "importedModules": ["Fixture"]}),
            "missing module record": json.dumps({**report, "modules": modules[:1]}),
            "missing declaration record": json.dumps({
                **report, "modules": [{**modules[0], "declarations": []}, modules[1]],
            }),
            "zero declarations": json.dumps({
                **report, "modules": [{**modules[0], "count": 0, "declarations": []}, modules[1]],
            }),
        }
        for case, output in invalid_outputs.items():
            with self.subTest(case=case), self.assertRaisesRegex(SystemExit, "Invalid audit report"):
                run.return_value = subprocess.CompletedProcess([], 0, output, "")
                audit_axioms(["Fixture"], expected)


class LeanAuditTests(unittest.TestCase):
    lean: str
    scratch: Path

    @classmethod
    def setUpClass(cls):
        cls.cwd = Path(tempfile.mkdtemp(dir=cls.scratch, prefix="fixtures-"))
        cls.env = dict(os.environ, LEAN_PATH=str(cls.cwd))
        for var in ("TMP", "TEMP", "TMPDIR"):
            cls.env[var] = str(cls.cwd)

    def compile_module(self, name, code):
        source = self.cwd / f"{name}.lean"
        source.write_text(code, encoding="utf-8")
        result = subprocess.run(
            [self.lean, "-o", f"{name}.olean", source.name],
            cwd=self.cwd,
            env=self.env,
            capture_output=True,
            encoding="utf-8",
        )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(result.stdout, "")
        return source

    def audit(self, root, *expected):
        return audit_axioms(
            [root], {root, *expected}, lean_command=[self.lean], cwd=self.cwd, env=self.env
        )

    def test_explicit_source_inventory(self):
        with self.assertRaisesRegex(SystemExit, "nonempty"):
            check_sources([])
        extra = self.cwd / "SeparateAnalysis.lean"
        extra.write_text("theorem clean' : True := True.intro", encoding="utf-8")
        self.assertEqual(check_sources([extra]), 1)
        extra.write_text("private axiom fabricated' : True", encoding="utf-8")
        with self.assertRaisesRegex(SystemExit, "Forbidden token"):
            check_sources([extra])

    def test_silent_module_with_private_and_primed_theorems(self):
        source = self.compile_module("AuditClean", """\
module
/- nested /- native_decide -/ axiom ignored -/
private theorem hidden' : True := True.intro
public theorem clean' : True = True := propext ⟨fun _ => hidden', fun h => h⟩
""")
        check_source(source)
        self.assertEqual(self.audit("AuditClean"), 2)

    def test_private_primed_and_unused_axioms_fail_without_prints(self):
        self.compile_module("AuditBad", """\
module
private axiom fabricated' : False
private axiom unused' : True
private theorem unprinted' : True := False.elim fabricated'
""")
        diagnostics = io.StringIO()
        with contextlib.redirect_stderr(diagnostics), self.assertRaisesRegex(SystemExit, "Lean audit failed"):
            self.audit("AuditBad")
        for forbidden in ("fabricated'", "unused'", "unprinted'"):
            self.assertIn(forbidden, diagnostics.getvalue())

    def test_native_decide_is_rejected_by_source_policy_and_kernel_dependencies(self):
        source = self.compile_module("AuditNative", """\
theorem nativeProof' : (2 : Nat) + 2 = 4 := by native_decide
""")
        with self.assertRaisesRegex(SystemExit, "native_decide"):
            check_source(source)
        diagnostics = io.StringIO()
        with contextlib.redirect_stderr(diagnostics), self.assertRaisesRegex(SystemExit, "Lean audit failed"):
            self.audit("AuditNative")
        self.assertIn("nativeProof'", diagnostics.getvalue())

    def test_missing_expected_module_and_empty_declarations_fail(self):
        self.compile_module("AuditNoDeclarations", "import Init\n")
        diagnostics = io.StringIO()
        with contextlib.redirect_stderr(diagnostics), self.assertRaisesRegex(SystemExit, "Lean audit failed"):
            self.audit("AuditNoDeclarations", "AuditNotImported")
        self.assertIn("AuditNotImported is absent", diagnostics.getvalue())
        diagnostics = io.StringIO()
        with contextlib.redirect_stderr(diagnostics), self.assertRaisesRegex(SystemExit, "Lean audit failed"):
            self.audit("AuditNoDeclarations")
        self.assertIn("zero declarations", diagnostics.getvalue())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=str, required=True)
    parser.add_argument("--scratch", type=Path, required=True)
    args = parser.parse_args()
    LeanAuditTests.lean = args.lean
    LeanAuditTests.scratch = args.scratch.resolve(strict=True)
    unittest.main(argv=[sys.argv[0]], verbosity=2)
