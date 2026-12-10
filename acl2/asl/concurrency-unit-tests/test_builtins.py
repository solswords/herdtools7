"""Value and error checks independent of Herd's supported scalar types."""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest

from run import HERE, ROOT, Outcome, acl_result


class BuiltinTests(unittest.TestCase):
    args = SimpleNamespace(
        aslref=os.getenv("ASLREF", ROOT / "_build/default/asllib/aslref.exe"),
        acl2=os.getenv("ACL2", ROOT.parent / "acl2/saved_acl2"),
        keep_output=False,
        no_primitives=False,
    )

    def test_native_outcomes(self):
        errors = {"sint-empty", "floor-log2-zero", "floor-log2-negative"}
        for source in sorted((HERE / "cases").glob("builtin-*.asl")):
            with self.subTest(case=source.stem):
                result = subprocess.run([self.args.aslref, source], capture_output=True,
                                        text=True, timeout=120)
                if source.stem.removeprefix("builtin-") in errors:
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn("ASL Dynamic error (DE_DAF)", result.stderr)
                else:
                    self.assertEqual(result.returncode, 0, result.stderr)

    def test_acl2_rounding(self):
        for name in ("roundup", "rounddown", "roundtowardszero"):
            with self.subTest(case=name), TemporaryDirectory() as tmp:
                case = HERE / "cases" / f"builtin-{name}.asl"
                outcome, _ = acl_result(self.args, case, Path(tmp), [])
                self.assertEqual(outcome, Outcome("normal"))
