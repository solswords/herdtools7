
ACL2 ASL interpreter
=====================

This directory contains an implementation of the ASLRef interpreter in the
[ACL2](https://www.cs.utexas.edu/~moore/acl2) theorem prover.

Installation
------------

The interpreter requires an up-to-date (Github bleeding-edge) copy of
the [ACL2 system and books](https://github.com/acl2/acl2). To install, see
[this installation guide](https://www.cs.utexas.edu/~moore/acl2/current/HTML/installation/installation.html).

Ensure the following environment variables are set and exported:

    ACL2_DIR=<path to the root of your ACL2 git clone>
    ACL2ASL_DIR=<this directory>
    ACL2=${ACL2_DIR}/saved_acl2
    ACL2_SYSTEM_BOOKS=${ACL2_DIR}/books
    ACL2_IMAGES=${ACL2ASL_DIR}/bin
    ACL2_IMAGE_SRC_DIR=${ACL2ASL_DIR}/image-src
    ACL2_PROJECTS=${ACL2ASL_DIR}/PROJECT_DIRS
    PATH=${ACL2_SYSTEM_BOOKS}/build:${ACL2ASL_DIR}/bin:$PATH

The `env.sh` script in this directory can be sourced to set up the latter
variables once the first two (ACL2_DIR and ACL2ASL_DIR) are set.

Once these are set, an ACL2 executable with the ASL interpreter code
pre-loaded can be built using (Gnu) `make` in this directory. Using
Make's parallel build capability is very useful to speed this up;
e.g., `make -j 8`.

To run examples, aslref must also be built and installed in your PATH --
see [`README.md`](../../asllib/README.md) in `asllib`.

Usage
-----

The ACL2 ASL interpreter reads an ASL type-checked AST which can be
dumped by aslref using the `--print-lisp` option. E.g.,

    aslref --print-lisp --no-exec mytest.asl > mytest.asl.lsp

The file `tests/run-interactive.lsp` can be used to run the ASL
program interactively in acl2asl as follows:

    (assign :fname "mytest.asl.lsp")
    (ld "run-interactive.lsp")

Proofs showing the correctness of the ASL stdlib functions are in
proofs/stdlib/. They can be run using `make` in that directory.

The script `bin/run-acl2asl.sh` takes an asl file as an argument, uses
aslref to write out the AST object, then runs the interpreter on that
object using acl2asl. It prints the output from the ACL2 ASL
interpreter and exits with either the status returned from the ASL
"main" function if it completed successfully, or 1 otherwise,
including in cases of runtime errors or uncaught exceptions.

Testing
-------

The `compliance` subdirectory provides a Python/PyYAML harness for running the
executable ASLRef compliance tests with ACL2. See
[`compliance/README.md`](compliance/README.md) for setup, filtering, and results.

Running `make` in the aslreftests subdirectory replicates the aslref
regression tests using acl2asl. The output is a set of diffs showing
what the output/status of each run was supposed to be versus what it
is.

The output when there is an error differs between aslref and acl2asl;
we aren't likely to fix all these differences because this would
require reimplementing all the pretty printing. For now, when both
interpreters produce a dynamic error, we don't compare their outputs.

A lighter set of tests can be run using `make` in the tests
subdirectory. These consist of most aslref tests that are supposed to
complete without error.

Both of these test builds leave `*.t` files under their subdirectories,
which can disrupt dune-based testing of herdtools and asllib. Run
`make clean` in both test subdirectories to fix this.


Concrete ASL execution graphs
-----------------------------

Include `concurrent-interp` to use the experimental graph evaluator. For
example, in package ASL with the oracle stobj bound, the following evaluates
one statement and returns three values.

```lisp
(eval_stmt-graph env stmt :clk clk :orac orac
                 :context (initial-graph-context memory-reads))
```

The values are the usual evaluation result, the updated oracle, and the graph
context. Start each independent execution with a fresh context. Read the graph
with `graph-context->fragment`. Its `nodes`, `edges`, and `outputs` fields
represent sets. A node has the form `(id direction scope identifier value)`.
For a raw memory access, scope is `:memory`, the identifier is a concrete byte
address, and the ASL bitvector value retains the access width. An edge has the
form `(source label target)`. Ordered composition connects each left output to
every right node and exposes exactly the right outputs, even when the right
graph is empty. Parallel composition takes the union of the outputs.

Local scopes have the form `(function-name call-id)`. Direct evaluation outside
a subprogram uses `:entry`. Calls and events share a monotonically increasing
supply, and returning or throwing restores the caller's scope. The numerical
IDs carry no ordering semantics. Herd numbers invocations per function and
also records the processor. This interpreter currently describes one execution
on one thread.

The implemented rules cover identifier reads, scalar declarations and
assignments (including the prepared scalar target in the development ASL
revision), independent ordinary binary operands, conditional expressions,
short-circuit operators, conditional statements, and statement sequencing.
The concurrent interpreter recognizes the pseudo-architecture names
`read_memory` and `write_memory` after subprogram lookup and arity checking,
including declarations with ASL fallback bodies. These names are reserved in
this mode. Addresses are 64-bit bitvectors and supported widths in bits are
8, 16, 32, 64 and 128. Each read consumes an unsigned integer of the requested
width from `memory-reads`. An exhausted list or out-of-range value gives an
evaluation error. Writes emit events. A read after a write still takes its
value from the supplied list. ASL `ARBITRARY` continues to use the oracle.

### Current differences and coverage limits

- Graph generation is partial. The evaluator can return a normal ASL result
  for a construct whose graph annotations are incomplete. In particular,
  formal parameter writes, synthetic return slots, per-result dependencies,
  destructuring, compound l-values, collection fields, loop bookkeeping,
  patterns, type checks, and exception handling still need rule-by-rule work.
  The existing sequential treatment of tuple returns also applies here.
  Fragments collected before an interpreter error are diagnostic.
- Conditional edges implement the specification's `ordered_ctrl`. Herd can
  insert a branch/commit event or use its backend ternary operation. The raw
  memory operations currently collect argument outputs into one data
  dependency. Herd identifies address ports and distinguishes access
  annotations. Architectural register accesses, extended memory primitives,
  and those annotations remain to be implemented. This book operates before
  `asl.cat` and does not construct reads-from edges.
- The sequential generator erases the graph annotations before saving the
  command used by the existing trace and arbvals generators. The sequential
  signatures, oracle handling, primitive dispatch and return conventions are
  preserved. Loading `interp` additionally defines the erasure function and
  saves the annotated template. The generated concurrent recursion is admitted
  in logic mode. Guard verification and a general theorem relating graph
  evaluation to sequential evaluation are outstanding.

Certify `concurrent-interp-tests` for executable examples on both assignment
paths, repeated calls, conditional outputs, and external memory values.
