"""Check protocol boundaries and ensure infrastructure failures cannot pass."""

from argparse import Namespace
from pathlib import Path
import sys
import tempfile
import unittest

import run


class ResultTests(unittest.TestCase):
    def transcript(self, output="", result="SUCCESS"):
        return f"ACL2 startup\nTOKEN BEGIN\n{output}\nTOKEN END\nTOKEN RESULT {result}\nprompt"

    def test_exact_output_boundaries(self):
        for output in ("", "hello", "hello\n", "\nhello\n\n", "~% café", "a\rb\r\n"):
            with self.subTest(output=output):
                self.assertEqual(run.parse_result(self.transcript(output), "TOKEN"),
                                 {"outcome": "SUCCESS", "output": output})

    def test_runtime_code(self):
        result = run.parse_result(self.transcript("partial\n", "ERROR DE_DAF: assertion"), "TOKEN")
        self.assertEqual(result["error"], "DE_DAF")
        self.assertEqual(result["output"], "partial\n")

    def test_error_code_must_identify_the_error(self):
        result = run.parse_result(self.transcript(result="ERROR internal failure mentioning DE_DAF:"), "TOKEN")
        self.assertIsNone(result["error"])
        self.assertTrue(run.compare({"outcome": "FAILURE", "error": "DE_DAF"}, result))

    def test_incomplete_or_duplicate_transcript(self):
        for text in ("", "TOKEN BEGIN\n", self.transcript() + "\nTOKEN END\n",
                     self.transcript().replace("RESULT SUCCESS", "RESULT BOOM")):
            with self.subTest(text=text), self.assertRaises(ValueError):
                run.parse_result(text, "TOKEN")

    def test_compare_ignores_tool_diagnostics_and_locations(self):
        expected = {"outcome": "FAILURE", "error": "DE_UE", "error_line": 3, "info": "ASLRef"}
        actual = {"outcome": "FAILURE", "error": "DE_UE", "output": "", "info": "ACL2"}
        self.assertEqual(run.compare(expected, actual), [])

    def test_wrong_error_is_a_failure(self):
        self.assertTrue(run.compare({"outcome": "FAILURE", "error": "DE_LE"},
                                    {"outcome": "FAILURE", "error": "DE_DAF", "output": ""}))

    def test_trailing_newline_matters(self):
        self.assertTrue(run.compare({"outcome": "SUCCESS", "output": "hi\n"},
                                    {"outcome": "SUCCESS", "output": "hi"}))

    def test_frontend_rejection_is_not_expected_runtime_failure(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            source = root / "test.asl"
            source.write_text("not an ASL program")
            source.with_suffix(".yaml").write_text("outcome: FAILURE\nerror: DE_DAF\n")
            args = Namespace(tests=root, build_dir=root / "results", aslref="/usr/bin/false",
                             acl2asl="/must/not/run", timeout=5)
            result = run.run_test(source, args)
            self.assertEqual(result["status"], "ERROR")
            self.assertIn("frontend failed", result["reason"])
            self.assertFalse((args.build_dir / "cases/test.asl/acl2.stdout").exists())

    def test_missing_metadata_is_error(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            source = root / "missing.asl"
            source.touch()
            result = run.run_test(source, Namespace(tests=root, build_dir=root / "results"))
            self.assertEqual(result["status"], "ERROR")

    def test_no_exec_does_not_launch_tools(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            source = root / "static.asl"
            source.touch()
            source.with_suffix(".yaml").write_text("mode: no-exec\noutcome: SUCCESS\n")
            result = run.run_test(source, Namespace(tests=root, build_dir=root / "results"))
            self.assertEqual(result["status"], "SKIP")

    def test_rerun_removes_stale_logs(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            source = root / "static.asl"
            source.touch()
            source.with_suffix(".yaml").write_text("mode: no-exec\noutcome: SUCCESS\n")
            directory = root / "results/cases/static.asl"
            directory.mkdir(parents=True)
            (directory / "acl2.stdout").write_text("previous result")
            run.run_test(source, Namespace(tests=root, build_dir=root / "results"))
            self.assertFalse((directory / "acl2.stdout").exists())

    def test_timeout_retains_logs(self):
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            with self.assertRaisesRegex(ValueError, "timed out"):
                run.run_process([sys.executable, "-c", "import time; time.sleep(10)"],
                                directory, "slow", 0.1, None)
            self.assertTrue((directory / "slow.stdout").exists())

    def test_lisp_paths_preserve_special_characters(self):
        self.assertEqual(run.lisp_string('a\\b"c\nd'), '"a\\\\b\\"c\nd"')


if __name__ == "__main__":
    unittest.main()
