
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
                 :context (initial-graph-context))
```

To include global initialization and the invocation of `main`, use the
typed program and its static environment:

```lisp
(eval_main-graph tenv ast (initial-graph-context) :orac orac)
```

The values are the usual evaluation result, the updated oracle, and the graph
context. Start each independent execution with a fresh context. Read the graph
with `graph-context->fragment`. Its `nodes`, `edges`, `outputs`, and `ctrl-outputs` fields
represent sets. A node has the form `(id direction scope identifier value)`.
For a raw memory access, scope is `:memory`, the identifier is a concrete byte
address, and the ASL bitvector value retains the access width. An edge has the
form `(source label target)`. Data and control composition connect the corresponding
left outputs to right events with no incoming causal edge. Other right
events receive program order. An event-free implicit continuation preserves
the earlier sources. Parallel composition unions each output set separately.
For a simple conditional, the guard and selected read can both supply data,
but only the selected read remains a control source once the guard controls
that read. Calls explicitly select return reads for both sets, using
`explicit-outputs` and `explicit-ctrl-outputs`.

Statement fragments can export writes to sequence later events in program
order. In a destructuring assignment that defers reading function results,
`deferred-order` holds these predecessors until the assignment reads the
selected slots. The pending call has empty data and control outputs.
The comparison harness checks raw ACL2 graphs for data or control edges
from writes and data edges into fixed storage reads. Memory reads can
receive data edges from the expressions computing their addresses.
A checked conversion orders the operand before the type check and retains
the operand’s data and control outputs on success.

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
Both interpreters execute the installed bodies of `read_memory` and
`write_memory`. On successful calls with a 64-bit address and matching
bitvector width, the concurrent graph represents the body by one memory
access and, for a read, a return slot. The read event carries the value
returned by the body. The write event carries the data argument. ACL2
accepts any natural width, including zero. Herd comparisons cover the five
widths representable by Herd's machine-size type.

### Running the ASL CAT model

With the ASL environment loaded and `cat2lisp` on PATH, run
`make -C ../cat check-asl` from this directory. This translates
[asl.cat](../../herd/libdir/asl.cat) and certifies the model and its
[regressions](../cat/asl-graph-tests.lisp). Run the target again after
changing the model. In ACL2, include the model book and pass the final
context from a successful concurrent evaluation.

```lisp
(include-book "../cat/asl-model")

(b* (((mv err results) (cat::eval-asl-model context))
     ((when err) err)
     (result (car results)))
  (list (cat::result->judgement result)
        (cat::env-lookup "AArch64" (cat::result->env result))))
```

The example assumes `context` is bound in the enclosing form. An evaluator
error and a `:forbidden` judgement are distinct. A failed `asl_determinism`
check stops evaluation before the final projection. For allowed executions
use `cat::env-lookup` for the eight names shown at the end of the model.
`show` has no display side effects. Event UIDs identify the original graph
nodes, which retain the ASL values.

The [translator](../cat/asl-graph.lisp) expects a complete single execution
with fresh IDs. It uses all three edge labels as generators of `partial_po`
and retains the direct data and control relations. It uses the greatest
earlier write ID at the same scoped location for `rf-reg`. This assumes
the interpreter's allocation order reflects storage updates. Reads from
initial state have no source event. Memory reads come from the oracle,
so memory `rf` is empty. The current model binds that relation but does
not use it to compute its outputs.

CAT event addresses are location indices, and the numeric value and
instruction-index fields are placeholders. The bridge is specific to
this model. Architectural globals follow `reg_of_scope_id` in
[ASLSem.ml](../../herd/ASLSem.ml#L539). Other ASL variables, return slots
and exception storage are local. The [architectural comparison harness](concurrency-unit-tests/README.md#comparing-architectural-graphs)
checks the judgement and all eight shown outputs against Herd.

### Current differences and coverage limits

- Graph generation is partial. The evaluator can return a normal ASL result
  for a construct whose graph annotations are incomplete.
  Direct calls retain the sequential singleton-array value for tuple returns.
  The graph context also records the scoped return slots.
  Fragments collected before an interpreter error are diagnostic.
- Conditional graphs follow Herd’s branch and ternary rules described below. Raw memory accesses carry data dependencies from actuals and the graph context
  marks events in the address argument as address ports. Architectural register
  accesses and extended memory primitives remain to be implemented. This book operates before
  `asl.cat` and does not construct reads-from edges.
- The sequential generator erases the graph annotations before saving the
  command used by the existing trace and arbvals generators. The sequential
  signatures, oracle handling, primitive dispatch and return conventions are
  preserved. Loading `interp` additionally defines the erasure function and
  saves the annotated template. The generated concurrent recursion is admitted
  with verified guards.

In the shared interpreter, `graph-bind` saves a graph value in a `b*`
binding. `graph-before` installs a context update before evaluating its
body. In `(graph-after result update body)`, `result` names the semantic
result of `body`, and `update` computes the returned graph context,
including on throws and errors. Each marker disappears from the sequential
evaluator. The `(:on-normal label)` form of `with-graph-composition`
combines fragments on normal completion and forwards the failing premise’s
fragment on a throw or error. [Interpreter annotations](interp.lisp) ·
[Graph operations](concurrent-interp.lisp)

### Execution erasure

Include `concurrent-erasure` for an unconditional rewrite theorem named
`<evaluator>-graph-erasure` for each of the 27 functions in the interpreter
mutual recursion. Given the same semantic inputs, clock, and oracle, the
concurrent call returns exactly the sequential result and final oracle for
every incoming graph context. Equality includes environments, thrown values,
and error backtraces. The proof uses a single mutual induction over the graph
evaluators. [Erasure book](concurrent-erasure.lisp)

Both interpreters evaluate every alternative in a pattern list, every
constraint in a constrained integer type, and every component in a tuple
type check. A later check can consume an oracle entry or raise an error even
after the Boolean result is determined. For example, with `x = 1` and
`z = 0`, both interpreters reach the division error in `x IN {1, 1 DIV z}`.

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
`tuple-*` fixtures, 24 full graphs matched. The six differences in that run exercised conditionals or throws. The current
conditional rules below retain the guard as a data source when the selected
arm is a literal.

### Conditional and loop graphs

A statement conditional records a `:branch` node after a successful guard.
The node carries the guard expression, its Boolean value, and the current scope.
Guard outputs supply data edges to the decision. The decision control-orders
the inputs of the selected arm. Expression conditionals and short-circuit
operators do the same when `graph-simple-expr` finds a call in either
arm, even if that arm is skipped. For a short-circuit operator only the right operand needs this
check. With simple arms, the guard’s control outputs supply the edges
directly. For example, when `b` is true, `if b then x else y` gives
`R(b) -ctrl-> R(x)`. A call in the guard alone leaves this rule unchanged.
An event-free arm receives no control edge. Both the decision (or guard)
and the selected expression can contribute to the result’s data dependencies.
A call explicitly selects its return-slot reads as outputs. If the selected
arm carries that explicit selection through a negation, a sum, or a nested
conditional, the enclosing conditional uses the arm’s outputs as well.

Each evaluated loop test emits a branch event, including the terminating test.
For `while`, the event records whether to iterate. For `repeat`, it records
the negated until condition. A return or throw from the first repeat body can
therefore finish the loop before any decision occurs.

In a `for` loop the starting bound supplies the initial index write.
Each test consumes the current index read and the original ending
bound, which is evaluated only once. This includes the test that exits
the loop. The execution limit precedes the loop in program order and
supplies no data to the body or tests. The event identifies the index,
direction and end bound. Continuing iterations read
and write the index again to perform the step.

Each decision control-orders the causal inputs of its continuation, including
inputs to the next test. Program order sequences the body, index step where
applicable, and next test. A return or throw keeps the prefix already executed.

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

A throwing subprogram returns its global environment with empty locals. Call unwinding
restores the caller's locals and preserves the callee's global updates.
Formal bindings remain in the graph when a subprogram throws. Ordinary
expression premises can still short-circuit. [ASL dynamic rules](../../asllib/doc/asl.spec) ·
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
   EvalGlobals orders initializer graphs. DeclareGlobal writes the initialized value in global scope. An explicit assignment to a global
   produces a write in the shared global scope.

   On the prepared-target path, indices and slice bounds are evaluated once.
   Their outputs, the replacement value and the old container reads
   independently supply the write. Destructuring saves a selector fragment
   per target, including empty slots for discards. Later selectors precede
   earlier writes by program order, and each write uses the environment
   from the preceding update. Collection field accesses
   use individual global names such as `bank.lo`. Each write carries the individual field value installed by the storage update.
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
   node set, and preservation of those invariants by composition. The erasure book proves
   sequential agreement for the full interpreter mutual recursion. Certify the sequential, concurrent, trace,
   and arbvals books and run the full differential suite. Account for each
   remaining difference by rule and each unsupported case by scope.

For each increment, certify the changed books, check the erased sequential
definition, and run the smallest differentiating fixture in full mode before
running the wider suite. Use body mode to localize differences. Once this
baseline is established, execution-address naming can be added as a separate
variant and checked against the sequential-ID graph up to renaming.
