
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

To include global initialization and the invocation of `main`, use the
typed program and its static environment:

```lisp
(eval_main-graph tenv ast (initial-graph-context memory-reads) :orac orac)
```

The values are the usual evaluation result, the updated oracle, and the graph
context. Start each independent execution with a fresh context. Read the graph
with `graph-context->fragment`. Its `nodes`, `edges`, and `outputs` fields
represent sets. A node has the form `(id direction scope identifier value)`.
For a raw memory access, scope is `:memory`, the identifier is a concrete byte
address, and the ASL bitvector value retains the access width. An edge has the
form `(source label target)`. Ordered composition connects each left output to
every right node and exposes the right outputs. An event-free right operand therefore
leaves the ordered graph with no outputs. Parallel composition takes the union of the outputs.

Local scopes have the form `(function-name call-id)`. Direct evaluation outside
a subprogram uses `:entry`. Calls and events share a monotonically increasing
supply, and returning or throwing restores the caller's scope. The numerical
IDs carry no ordering semantics. Herd numbers invocations per function and
also records the processor. This interpreter currently describes one execution
on one thread.

The implemented rules cover identifier reads, scalar declarations and
assignments, prepared array, slice, record, collection and destructuring
targets in the development ASL revision, independent ordinary binary operands, conditional expressions,
short-circuit operators, conditional statements, statement sequencing, and
`for`, `while`, and `repeat` loops.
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
  for a construct whose graph annotations are incomplete.
  Direct calls retain the sequential singleton-array value for tuple returns.
  The graph context also records the scoped return slots.
  Fragments collected before an interpreter error are diagnostic.
- Conditional edges implement the specification's `ordered_ctrl`. Herd can
  insert a branch/commit event or use its backend ternary operation. Raw memory accesses carry data dependencies from actuals and the graph context
  marks events in the address argument as address ports. Architectural register
  accesses and extended memory primitives remain to be implemented. This book operates before
  `asl.cat` and does not construct reads-from edges.
- The sequential generator erases the graph annotations before saving the
  command used by the existing trace and arbvals generators. The sequential
  signatures, oracle handling, primitive dispatch and return conventions are
  preserved. Loading `interp` additionally defines the erasure function and
  saves the annotated template. The generated concurrent recursion is admitted
  with verified guards. A general theorem relating graph evaluation to
  sequential evaluation remains outstanding.

Certify `concurrent-interp-tests` for executable examples on both assignment
paths, repeated calls, conditional outputs, and external memory values.

### Status as of 2026-12-08

At revision `49f9d3c5e`, the shared evaluator generates a guard-verified
concurrent recursion. The sequential expansion was checked for equality with
the pre-annotation evaluator command at `f8ad92848`. That check establishes
what the generator emits. It does not establish that erasing the result of a
concurrent *execution* recovers the sequential result.

| Evidence | What it establishes |
| --- | --- |
| ACL2 certification | The concurrent book and its regression book certified. The regressions exercise local scope identity, scalar assignments on both interpreter paths, fragment outputs, and external memory reads. |
| Original 11 differential fixtures | Eight body graphs agreed. The three body differences involved a branch event, a primitive return slot, and formal-argument or return-slot accesses. All 11 full graphs differed at least at the return from `main`. |
| Return-boundary fixtures | Both procedure bodies agreed for fallthrough and bare return. Forwarded and parallel scalar returns exposed missing synthetic slot accesses. For an uncaught `Signal {payload = 17}`, both backends agreed on the payload, but only Herd emitted the synthetic write of the exception. The full throw comparison reports `DIFF`. |
| Limits of the evidence | A normal body comparison removes `main.return-0` and incident edges. A throw comparison checks the full graph. Matching dynamic errors establish agreement on the error code only. The harness can also stop before comparison on unsupported values, actions, or symbolic constraints. |

The working tree contains 39 ASL fixtures, including seven return-boundary
fixtures that are untracked at this revision. The results above come from
separate recorded runs. They are not a pass rate for all 39 fixtures.
The harness README gives the commands, comparison contract, and feature
inventory. [Differential tests](concurrency-unit-tests/README.md)

### Scalar return results

Full graphs match Herd for `empty`, `scalar-return`, `forwarded-return`,
`parallel-returns`, `independent-return`, `procedure-fallthrough`, and
`procedure-bare-return`. The caught and uncaught throw fixtures have no
result slot for the throwing callee. Both still report a missing synthetic
exception write. Across all 39 fixtures, 13 full graphs match, two dynamic
error codes match, 15 comparisons differ, and nine stop with harness errors.

### Argument and tuple-result semantics

ASL calls evaluate actuals in the existing order and retain each expression's
fragment. In the callee, each ordinary formal and then each type parameter
gets a write with data edges from its own actual. A direct call with supplied
values and no actual-expression fragments still writes its formals.

A syntactic tuple return writes one numbered slot per component. Returning a
stored tuple or forwarding a call writes the resulting tuple to one slot.
An expression call reads all slots; a destructuring assignment of a call
result to variables and discards reads only the selected slots. For a singleton
tuple-valued slot, each selected position reads that same slot. A tuple
declaration first evaluates its initializer as one expression, then binds the
names using the initializer's outputs. These follow the distinct
`SAssignCall` and `SDecl` rules. [ASL rules](../../asllib/doc/asl.spec)

The certified regression book compares the direct sequential and concurrent
tuple-return values and checks the slot accesses and final fragment outputs
for both development and EAC2 assignments. In the 67-fixture full run, 39
graphs matched, two dynamic-error codes matched, 18 graphs differed, and
eight fixtures stopped before comparison. Of the 30 `argument-*` and
`tuple-*` fixtures, 24 full graphs matched. The remaining six exercise a
conditional or a throw. Herd's ternary operation gives the condition a data
edge to the formal in `argument-conditional-fragment`; the ACL2 conditional
uses control ordering and the selected literal has no outputs. The other five
report missing branch or synthetic exception events.

### Conditional and loop graphs

`ECond` control-orders the guard before the selected expression. The three
short-circuit boolean operators use the same rule, with a literal arm for a
skipped operand. If the selected expression throws, the premise propagates
its throwing configuration. `SCond` explicitly composes the guard with the
selected block for continuing, returning, and throwing outcomes.

For a normally completing `for`, start, end, and limit graphs compose in
parallel and supply data edges to the index declaration and loop graph.
Each test reads the index, including the terminating test. A successful test
control-orders the iteration. The step reads the old index and writes the new
one with a data edge, after the body and before the next test.

For `while` and `repeat`, limit evaluation supplies data edges to the loop.
A continuing test control-orders its body, and the body precedes the next
test in program order. The exit test supplies the final outputs. The initial
`repeat` body runs before any test. A returning or throwing premise propagates
its own graph where a helper rule short-circuits. The enclosing statement
still performs any composition explicit in its returning or throwing rule.
[Dynamic rules](../../asllib/doc/asl.spec) · [Rule macros](../../asllib/doc/ASLFormal.tex)

The certified regression book checks the ASL edges and outputs directly.
Herd adds branch events and may represent a ternary choice with data edges.
It can also retain earlier events on an abrupt loop exit. Full graph comparison
exposes these differences. In `procedure-bare-return`, Herd preserves order
across a trailing event-free return. ASL ordered composition takes the right
operand's outputs even when empty. [Graph composition](../../asllib/doc/Semantics.tex)

In the 91-fixture full run, 39 graphs and four dynamic-error codes matched,
41 comparisons differed, and seven stopped before comparison. For normally
completing ascending and descending range fixtures, the event inventories
now agree on the index accesses; Herd also emits a branch event at each test.

### Exception graphs

A successful `throw e` writes the value of `e` to a fresh synthetic location.
The write event's ID names the location, and the expression's output events
supply its data edges. The context carries this location alongside the
throwing result's type and value. If evaluating `e` itself throws, only the
inner throw allocates a location.

A named handler reads that location, writes the value to its local binding,
and then evaluates the block. The read supplies the binding write's data
edge. The throw precedes binding, and binding precedes the block in program
order. This counts the read in `catch_named` once: the graph returned by
`declare_local_identifier_m` already contains its input read. Counting that
read again as a separate ordered operand would introduce a self-edge.
Unnamed and fallback handlers simply order the incoming graph before their
block. A handler that explicitly throws its bound value creates a fresh
location. An unmatched try propagates the original location and graph.

A throwing subprogram returns its throwing environment. Call unwinding
restores the caller's locals and preserves the callee's global updates.
Short-circuiting expression and subprogram premises propagate the throwing
graph directly; successful-formal and ordinary operand composition applies
on normal completion. [ASL dynamic rules](../../asllib/doc/asl.spec) ·
[Short-circuit rule macros](../../asllib/doc/ASLFormal.tex)

Of the 19 exception-focused fixtures, 15 full graphs and two dynamic-error
codes match Herd. Two unwinding graphs differ. Herd retains argument-binding
and branch events in the recursive case. In the unmatched-handler case it
also emits another copy of the throwing expression's effects and a second
synthetic write; ASL `catch_none` forwards the original graph and location.
The full 110-fixture run has 59 matching graphs, six matching error codes,
43 graph differences, and two harness errors.

### Proposed sequence to completion

The target is a concrete **raw ASL execution**. Use the ASL dynamic rule as
the authority for each language construct and the checked-out Herd backend
for unspecified primitives. Where the two describe different graphs, record
the rule, the observed difference, and the intended comparison. Keep explicit
memory-read inputs and sequential event and invocation IDs throughout these
milestones. [ASL rules](../../asllib/doc/asl.spec) · [Herd ASL backend](../../herd/ASLSem.ml)

1. **Scalar returns, including the entry point (implemented for ASL bodies).** Write the returned
   value to `return-0` in the callee's invocation scope. Carry the scoped
   location to the consumer and emit its read there. Use the return expression's
   outputs for the write's data dependencies. An earlier unrelated statement
   may contribute program order. Check full graphs for `empty`, `scalar-return`,
   `forwarded-return`, `parallel-returns`, and `independent-return`. Check that
   fallthrough, bare return, and throw produce no result slot in the callee.
2. **Separate fragments across calls and variable/discard destructuring (implemented).** Give each
   argument and type parameter its own value and graph when binding formals.
   Preserve each returned component through tuple assignment and discard.
   Resolve the sequential evaluator's existing tuple-return convention
   explicitly before changing either generated interface. Use repeated and
   recursive calls to check scope restoration, and `tuple-call-results` to
   check that consuming one component introduces only its dependencies.
3. **Exceptional and conditional control flow (implemented for the ASLv1 rules above).**
   The exception, conditional, and loop fixtures check handler selection,
   return and throw propagation, graph dependencies, and iteration boundaries.
4. **Global storage and structured operations (implemented).** The concurrent
   entry point `eval_main-graph` evaluates global initializers before entering
   main and threads their event supply and memory inputs through the call.
   EvalGlobals orders initializer graphs. DeclareGlobal updates storage
   without emitting a declaration write. An explicit assignment to a global
   produces a write in the shared global scope.

   On the prepared-target path, indices and slice bounds are evaluated once.
   Their outputs data-order the assignment fragment. The replacement value
   and reads of the old container supply the recursive write. Destructuring
   uses the environment from each preceding write. Collection field accesses
   use individual global names such as `bank.lo`. The checked-in
   LESetCollectionFields rule attaches the full RHS to each field write,
   while readback observes the field's stored bits. Herd emits declaration
   writes and labels collection writes with the individual field values.
   Direct ACL2 regressions check the specification graphs for these cases.
5. **Primitive contract and concrete replay.** Raw loads and native value-returning
   primitives now write a callee return slot for normal call consumption. Full
   comparison preserves the raw access direction, width, 64-bit address, value,
   address-port membership, and a single renaming of events and scopes. Raw Herd
   memory events must be neutral, explicit virtual accesses. The independent
   address/payload store and the swapped-port comparator test exercise this.
   Integer oracle replay, repeated external reads, equality guards and ternary
   constraints are covered by the [harness](concurrency-unit-tests/README.md).

   The architectural extension inventory follows [Herd's ASL primitive declarations](../../herd/ASLSemPrimitives.asl):
   `read_register` and `write_register` access numbered 64-bit registers.
   `read_memory_gen` and `write_memory_gen` add an access descriptor and access
   class. `ReadPtePrimitive` and `WritePtePrimitive` access page tables.
   Translation uses `ComputePtePrimitive`, `GetOAPrimitive`, `OffsetPrimitive`,
   `IsVirtual`, `GetHaPrimitive` and `GetHdPrimitive`. Faults and barriers
   require `DataAbortPrimitive`, `primitive_isb`, `primitive_dmb` and
   `primitive_dsb`. These extensions require distinct location, attribute,
   fault or barrier representations beyond the plain read/write contract.
6. **Close the rule and proof coverage.** Track each executable rule against
   its annotation, fixture, and any justified Herd divergence. Check normal
   return values and fragment outputs in addition to labeled graph relations.
   Establish event-ID freshness, edge endpoints and outputs belonging to the
   node set, and preservation of those invariants by composition. Prove
   sequential agreement for shared semantics under matching oracle and
   primitive choices, accounting explicitly for the graph interpreter's
   external-memory overrides. Certify the sequential, concurrent, trace,
   and arbvals books and run the full differential suite. Account for each
   remaining difference by rule and each unsupported case by scope.

For each increment, certify the changed books, check the erased sequential
definition, and run the smallest differentiating fixture in full mode before
running the wider suite. Use body mode to localize differences. Once this
baseline is established, execution-address naming can be added as a separate
variant and checked against the sequential-ID graph up to renaming.
