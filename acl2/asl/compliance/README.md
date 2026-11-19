# ASL compliance tests with ACL2

This harness runs the executable tests from `asllib/compliance/tests` using
the ACL2 ASL interpreter. It reads the existing `.asl` / `.yaml` pairs in place;
it does not change or promote the reference expectations.

## Setup and running

Build `aslref` and the saved `acl2asl` image as described in
[`../README.md`](../README.md). The image must match the current ACL2 interpreter
sources and ASLRef's Lisp AST format. The harness uses `aslref` from `PATH` and
`../bin/acl2asl` by default.

From this directory, install PyYAML in a virtual environment and run:

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
make PYTHON=.venv/bin/python
```

Options can be passed directly or through Make's `ARGS`:

```sh
# Run up to four tests concurrently.
make PYTHON=.venv/bin/python ARGS='-j 4'

# Select tests by substrings of their paths, combined with OR.
.venv/bin/python run.py definition/AssertionStatement.asl SemanticsRule.SWhile

# Discover selected tests without starting either interpreter.
.venv/bin/python run.py --list semantics/

# Override executables and the per-process timeout in seconds.
.venv/bin/python run.py --aslref /path/to/aslref --acl2asl /path/to/acl2asl --timeout 120

# Run the harness's own tests.
make check PYTHON=.venv/bin/python
```

`ASLREF` and `ACL2ASL` also supply executable defaults. Each names one executable,
not a shell command. `--tests` selects an alternative test tree; `--build-dir`
selects an alternative output directory. Defaults are relative to this script,
so it can also be run from another working directory.

## What is compared

For `mode: exec` (also the default when mode is omitted), the harness runs
`aslref --no-exec --no-stdlib0 --print-lisp -1 FILE` to produce the typed AST and
static environment, then loads them into a fresh saved ACL2 image. The Lisp
runner calls `asl::run`, which is defined in `toplevel.lisp` and uses `interp.lisp`.

The comparisons are:

- `outcome`: normal completion is `SUCCESS`; interpreter errors and uncaught
  exceptions are `FAILURE`. As in the reference compliance runner, the integer
  returned by `main` is ignored.
- `output`: program output must match exactly, including trailing newlines and
  output preceding a runtime failure. Omitted output means the empty string.
- `error`: runtime errors must have the expected `DE_*` code at the start of
  their description. Uncaught exceptions are classified as `DE_UE`. An error
  without a code fails comparison, even if failure was expected.

`info` and `error_line` are not compared: diagnostics and source-location
reporting differ between the tools. No error-description heuristic substitutes
for a missing error code. Tests using `ARBITRARY` can disagree because the two
interpreters choose different permitted values; these remain visible as failures.

`mode: no-exec` tests are reported as `SKIP`. They concern parsing, typechecking,
or static semantics, which this interpreter delegates to ASLRef. They are not
counted as ACL2 passes, and the harness does not validate their expected frontend
errors. Use `dune runtest asllib/compliance` to run the reference frontend suite.

## Results and diagnostics

Each selected test prints `PASS`, `FAIL`, `ERROR`, or `SKIP`:

- `FAIL` means ACL2 returned an interpreter result that differs from expectations.
- `ERROR` means the test could not be evaluated: for example, invalid/missing
  metadata, frontend rejection of an executable test, an ACL2 guard violation,
  a crash, malformed runner output, or a timeout. These never satisfy an expected
  runtime failure.

The exit status is 0 for passes/skips only, 1 if there are comparison failures,
and 2 if there are harness errors (including command-line/setup errors).

`_build/summary.json` contains counts and per-test results. Per-test directories
under `_build/cases/` mirror the source paths and contain `result.yaml`, the
frontend's `frontend.stdout` (the Lisp AST) and `frontend.stderr`, and, when ACL2
was started, `input.lsp`, `driver.lsp`, `acl2.stdout`, and `acl2.stderr`. Raw ACL2
logs include startup messages and error details; only output between unique
per-run delimiters is compared with the expected ASL output.

Rerunning a selection replaces its results and the summary. Files for tests
outside that selection may remain; the summary describes only the latest run.
Avoid concurrent invocations sharing a build directory. `make clean` removes
the default `_build` directory.
