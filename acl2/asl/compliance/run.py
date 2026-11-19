#!/usr/bin/env python3
"""Run ASLRef compliance execution tests using the ACL2 ASL interpreter."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from collections import Counter
import difflib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import uuid

try:
    import yaml
except ImportError:
    sys.exit("PyYAML is required; install with: python3 -m pip install -r requirements.txt")


HERE = Path(__file__).resolve().parent
ASL_DIR = HERE.parent
DEFAULT_TESTS = ASL_DIR.parents[1] / "asllib/compliance/tests"


def lisp_string(text):
    """Quote a Common Lisp string (JSON quoting does not preserve newlines)."""
    return '"' + str(text).replace('\\', '\\\\').replace('"', '\\"') + '"'


def read_expected(source):
    with source.with_suffix(".yaml").open() as stream:
        expected = yaml.safe_load(stream)
    if not isinstance(expected, dict):
        raise ValueError("metadata must be a YAML mapping")
    if expected.get("mode", "exec") not in ("exec", "no-exec"):
        raise ValueError("invalid mode")
    if expected.get("outcome") not in ("SUCCESS", "FAILURE"):
        raise ValueError("missing or invalid outcome")
    if "output" in expected and not isinstance(expected["output"], str):
        raise ValueError("output must be a string")
    if expected["outcome"] == "FAILURE" and not isinstance(expected.get("error"), str):
        raise ValueError("FAILURE requires an error code")
    return expected


def parse_result(stdout, token):
    begin, end = f"\n{token} BEGIN\n", f"\n{token} END\n"
    if stdout.count(begin) != 1 or stdout.count(end) != 1:
        raise ValueError("missing or duplicate ACL2 output delimiters (see acl2.stdout)")
    _, rest = stdout.split(begin, 1)
    output, trailer = rest.split(end, 1)
    lines = trailer.splitlines()
    if not lines:
        raise ValueError("missing ACL2 result")
    if lines[0] == f"{token} RESULT SUCCESS":
        return {"outcome": "SUCCESS", "output": output}
    prefix = f"{token} RESULT ERROR "
    if not lines[0].startswith(prefix):
        raise ValueError("invalid ACL2 result")
    description = lines[0][len(prefix):]
    match = re.match(r"(DE_[A-Z]+):", description)
    return {"outcome": "FAILURE", "output": output,
            "error": match[1] if match else None, "info": description}


def compare(expected, actual):
    problems = []
    if expected["outcome"] != actual["outcome"]:
        problems.append(f"outcome: expected {expected['outcome']}, got {actual['outcome']}")
    if actual["outcome"] == "FAILURE" and actual.get("error") is None:
        problems.append(f"unclassified ACL2 error: {actual.get('info', '')}")
    elif expected.get("error") != actual.get("error"):
        problems.append(f"error: expected {expected.get('error')}, got {actual.get('error')}")
    wanted, got = expected.get("output", ""), actual["output"]
    if wanted != got:
        diff = "".join(difflib.unified_diff(
            wanted.splitlines(keepends=True), got.splitlines(keepends=True),
            fromfile="expected output", tofile="actual output"))
        problems.append(f"output differs: expected {wanted!r}, got {got!r}\n{diff}")
    return problems


def run_process(command, directory, label, timeout, env, input_text=None):
    # Files retain partial output on timeout and keep large ASTs off the heap.
    with (directory / f"{label}.stdout").open("w") as stdout, \
         (directory / f"{label}.stderr").open("w") as stderr:
        with subprocess.Popen(command, cwd=directory, env=env, stdin=subprocess.PIPE,
                              stdout=stdout, stderr=stderr, text=True,
                              start_new_session=True) as process:
            try:
                process.communicate(input=input_text, timeout=timeout)
            except subprocess.TimeoutExpired:
                os.killpg(process.pid, signal.SIGKILL)
                process.communicate()
                raise ValueError(f"{label} timed out after {timeout:g}s") from None
            return process.returncode


def run_test(source, args):
    relative = source.relative_to(args.tests)
    directory = args.build_dir / "cases" / relative
    directory.mkdir(parents=True, exist_ok=True)
    # A failed or skipped rerun must not retain a previous run's output.
    for name in ("result.yaml", "frontend.stdout", "frontend.stderr", "acl2.stdout",
                 "acl2.stderr", "input.lsp", "driver.lsp", "PROJECT_DIRS"):
        (directory / name).unlink(missing_ok=True)
    report = {"test": relative.as_posix()}
    try:
        expected = read_expected(source)
        report["expected"] = expected
        if expected.get("mode", "exec") == "no-exec":
            report.update(status="SKIP", reason="frontend-only test; ACL2 consumes typed ASTs")
        else:
            env = os.environ.copy()
            # PROJECT_DIRS in the parent uses '.', so supply an absolute mapping
            # for the isolated per-test working directory.
            projects = directory / "PROJECT_DIRS"
            projects.write_text(f":ACL2ASL {lisp_string(ASL_DIR)}\n")
            env["ACL2_PROJECTS"] = str(projects)
            command = [args.aslref, "--no-exec", "--no-stdlib0", "--print-lisp", "-1", str(source)]
            status = run_process(command, directory, "frontend", args.timeout, env)
            if status != 0:
                raise ValueError(f"ASLRef frontend failed (exit {status}); ACL2 was not run")
            token = "ACL2-COMPLIANCE-" + uuid.uuid4().hex
            forms = (
                '(in-package "ASL")\n'
                f'(assign :compliance-token {lisp_string(token)})\n'
                '(assign :static-env nil)\n(assign :ast nil)\n'
                # Abort this LD on errors, then fall through to exit 2 below.
                f'(ld {lisp_string(directory / "driver.lsp")} :ld-error-action :return)\n'
                '(exit 2)\n')
            driver = (
                '(in-package "ASL")\n'
                '(read-ast-file-into-globals "frontend.stdout")\n'
                f'(ld {lisp_string(HERE / "run.lsp")} :ld-error-action :return)\n')
            (directory / "driver.lsp").write_text(driver)
            (directory / "input.lsp").write_text(forms)
            status = run_process([args.acl2asl], directory, "acl2", args.timeout, env, forms)
            if status != 0:
                raise ValueError(f"ACL2 process failed (exit {status}); see acl2.stdout/stderr")
            with (directory / "acl2.stdout").open(newline="") as stream:
                actual = parse_result(stream.read(), token)
            report["actual"] = actual
            problems = compare(expected, actual)
            report.update(status="FAIL" if problems else "PASS", reason="; ".join(problems))
    except (OSError, ValueError, yaml.YAMLError) as error:
        report.update(status="ERROR", reason=str(error))
    (directory / "result.yaml").write_text(yaml.safe_dump(report, sort_keys=False))
    return report


def executable(value):
    found = shutil.which(value)
    if found is None:
        raise ValueError(f"executable not found: {value}")
    return str(Path(found).resolve())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("patterns", nargs="*", help="substrings of relative test paths (OR)")
    parser.add_argument("--tests", type=Path, default=DEFAULT_TESTS)
    parser.add_argument("--build-dir", type=Path, default=HERE / "_build")
    parser.add_argument("--aslref", default=os.environ.get("ASLREF", "aslref"))
    parser.add_argument("--acl2asl", default=os.environ.get("ACL2ASL", str(ASL_DIR / "bin/acl2asl")))
    parser.add_argument("-j", "--jobs", type=int, default=1)
    parser.add_argument("--timeout", type=float, default=60, help="seconds per process (default: 60)")
    parser.add_argument("--list", action="store_true", help="list selected tests without executing")
    args = parser.parse_args()
    if args.jobs < 1 or args.timeout <= 0:
        parser.error("jobs and timeout must be positive")
    args.tests, args.build_dir = args.tests.resolve(), args.build_dir.resolve()
    sources = sorted(p for p in args.tests.rglob("*.asl")
                     if not args.patterns or any(s in p.relative_to(args.tests).as_posix()
                                                for s in args.patterns))
    if not sources:
        parser.error(f"no tests selected under {args.tests}")
    if args.list:
        for source in sources:
            print(source.relative_to(args.tests))
        return 0
    try:
        args.aslref, args.acl2asl = executable(args.aslref), executable(args.acl2asl)
    except ValueError as error:
        parser.error(str(error))
    reports = []
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for report in pool.map(lambda source: run_test(source, args), sources):
            reports.append(report)
            print(f"{report['status']:5} {report['test']}"
                  + (f": {report['reason']}" if report.get("reason") else ""), flush=True)
    counts = Counter(report["status"] for report in reports)
    summary = {"tests_dir": str(args.tests), "aslref": args.aslref, "acl2asl": args.acl2asl,
               "counts": {key: counts[key] for key in ("PASS", "FAIL", "ERROR", "SKIP")},
               "tests": reports}
    (args.build_dir / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print("\n" + ", ".join(f"{value} {key}" for key, value in summary["counts"].items()))
    print(f"Results: {args.build_dir / 'summary.json'}")
    return 2 if counts["ERROR"] else 1 if counts["FAIL"] else 0


if __name__ == "__main__":
    sys.exit(main())
