# ACL2–Herd ASL concurrency unit tests

Each fixture is an ASLv1 program. The runner typechecks it with ASLRef, loads
the typed AST and environment into ACL2, and calls `eval_subprogram-graph`
on `main`. It runs the same source through the checkout's `aslgraph` and
compares events and relations before `asl.cat`.

## Running the suite

Build the tools in the intended OCaml switch and certify the ACL2 books.
From the herdtools7 root, with `ACL2_DIR` set to the ACL2 source tree:

```sh
dune build herd/aslgraph.exe asllib/aslref.exe
cd acl2/asl
export ACL2ASL_DIR="$PWD"
. ./env.sh
cert.pl concurrent-interp toplevel
cd concurrency-unit-tests
python3 run.py
python3 run.py --body
python3 run.py --body cases/dependent-assignment.asl cases/memory-write.asl
python3 -B -m unittest test_compare
```

The runner uses Python's standard library. Override the binaries with
`--acl2`, `--aslref`, and `--aslgraph`. Each case runs in a fresh ACL2
process. By default the runner processes up to four fixtures concurrently, capped
by the detected CPU count. Use `-j 1` for serial execution or `--jobs N` to
set the concurrency limit. Results print in input order (filename order for
the default suite). Temporary AST files are removed after the run by default. Add `--keep-output`
to retain the typed AST, ACL2 input and log, Herd raw records, and each tool's
stderr. The runner prints the new output directory under the working directory.
Each case has its own numbered subdirectory, including cases that fail. Add a `.asl` file to
`cases/` to include it in both suite runs. The runner loads `memory-primitives.asl` as ordinary ASL. Sequential reads
evaluate `ARBITRARY: bits(N)` and sequential writes execute `pass`. The
concurrent ACL2 interpreter recognizes the two names and emits memory events. Herd supplies the
same names through its backend. List unsigned concrete read values in a
sibling `.reads` file in execution order. Stores and untaken reads consume
no entries. Run `python3 run.py cases/memory-*.asl` for the memory group.

The cases cover all five access widths, zero and maximum 64-bit addresses,
high-bit payloads, repeated reads around a store, a skipped read, and copying
a loaded byte to another address. Herd's ToAArch64 conversion accepts
bitvectors up to 64 bits; the 128-bit store is a separate unsupported case.
Both evaluators emit primitive return-slot accesses for successful loads.

`PASS` means the selected comparison found an isomorphism. `DIFF` reports
a semantic difference. `ERROR` reports a tool failure or unsupported input.
Both DIFF and ERROR give a nonzero exit status. Known differences remain
visible and fail the comparison.

## Comparing architectural graphs

After the normal build above, run the following from this directory with
`cat2lisp` on PATH. Rebuild the model after editing `herd/libdir/asl.cat`.

```sh
make -C ../../cat check-asl
python3 run.py --architectural
python3 run.py --architectural --keep-output architectural/cast-load.asl
```

The default architectural run selects programs in `cases/` mentioning
memory primitives or the recognized scalar register globals, plus every
program in [architectural/](architectural/). Explicit paths override the
selection. The ordinary raw suite still uses `cases/`. Programs using
only local storage often project to empty graphs, although even those
programs can fail the determinism check.

Both sides run the repository's [asl.cat](../../../herd/libdir/asl.cat).
The [ACL2 driver](cat-driver.lsp) sends the completed context to
`cat::eval-asl-model`. Herd's `aslgraph --cat-records` solves registers
and reports the check judgement and shown bindings before the DOT
projection adds fallback edges. It disables transitive reduction for
the three relations. With `--keep-output`, compare the `CAT`, `SET` and
`REL` records in `acl2.log` and `herd.tsv`. IDs refer to the raw events
in the same file.

A rejected execution has only a judgement. For an allowed execution,
one event bijection must preserve all five sets (`AArch64`, its finals,
address, data and conditional-branch subsets) and all three direct
`aarch64_iico_*` relations. Relation endpoints can include branches
filtered out of the final `AArch64` set. The comparator retains these
endpoints and checks set membership separately. It adds no implied
program order. Register names SP, PC and Res correspond to `_SP_EL0`,
`_PC` and `RESADDR`. The comparison converts their 64-bit values to
unsigned integers. Concrete replay checks consumption in the backend,
so a consumed load omitted from the graph can be reported as a missing
event. Symbolic replay still needs supported constraints.

### Fixtures and observed differences

The `herd-*` fixtures adapt programs from
[Herd's ASL suite](../../../herd/tests/instructions/ASL/).
They exercise the ASL bodies with concrete values. The harness does
not evaluate litmus final-state predicates. The adaptations of
`write_mem`, `double-load` and `concat` use supported architectural
globals in place of numbered register primitives. The adaptations of
`func1`, `data-return-02` and `while1` add a load and a store to make
the data or control path observable. In particular, the identity
function passes a dependency through its argument, while the constant
return breaks it.

The first full concrete run covered 15 reused and 22 new programs.
It produced 20 passes, 16 differences and one error.

| Cases | Observation |
| --- | --- |
| Twelve allowed programs with register declarations | Herd uses local initialization scope for declaration writes. ACL2 identifies these writes as architectural by name. This can also add final writes and address sources. Removing just the initial writes and their incident edges in a diagnostic comparison made all twelve agree. The suite counts the full differences. |
| `tuple-cycle` | Herd rejects the cycle through a shared tuple RHS at `asl_determinism`. ACL2 accepts the execution. |
| `cast-load` | Both sides order three loads before the same-address store. Herd also gives both bound loads direct data edges to the store. ACL2 gives only the converted operand that dependency. |
| `discard-load` | Herd consumes the replay value but drops the discarded load. ACL2 includes the access. |
| `unmatched-catch` | The inner unmatched handler causes Herd to repeat the protected store, producing three stores in total. ACL2 produces two. |
| `memory-write-128` | The unresolved `ToAArch64` conversion prevents a concrete value comparison. |

Other cases cover repeated identical loads, overwritten equal register
values, a shared source for address and payload, branches with empty
arms, control through local storage, and a branch controlling a PC write.

## Full comparison after adding loop branch events

The full concrete run covered 167 fixtures. It reported 141 passes, 22
differences, and four errors. All 20 fixtures containing ASL loop statements
passed, including the error-code comparisons for exhausted limits. Symbolic mode
reported 140 passes, 23 differences, and four errors. Only `arbitrary-branch`
changed verdict: the symbolic ternary also contains a read from the unselected
arm.

| Fixtures | Explanation of the concrete result |
| --- | --- |
| `indexed-assignment`, `slice-assignment`, `storage-array-index-once`, `storage-array-nested-indices`, `storage-array-runtime-length`, `storage-collection-field-slice`, `storage-destructure-prepared-index`, `storage-record-array-slice`, `storage-slice-disjoint`, `storage-slice-forms` | Both graphs contain the same events. ACL2 gives the index or slice-bound read a direct data edge to the final write. Herd orders the read through the old-container read and omits the direct edge. In the runtime-length case the difference is at the later assignment to `a[[n - 1]]`. |
| `collection-fields`, `storage-collection-disjoint` | Both write the correct field-sized values. ACL2 sends the payload to both field writes in parallel. Herd data-orders the second write after the first. |
| `storage-type-all-bounds` | Both evaluate the operand and all three dynamic bounds. ACL2 makes the operand read a data source for the result write. Herd uses the bound reads as data sources. |
| `storage-discard-evaluates-rhs` | ACL2 retains the argument read and call effects for the discarded RHS. Herd omits them. |
| `exception-unmatched-unwinds` | In this run Herd evaluated the unmatched inner try twice, producing two writes to distinct exception locations. ACL2 evaluated it once. The unmatched-catcher discrepancy is documented in [ConcurrentGraphAmbiguities](../ConcurrentGraphAmbiguities.md#an-unmatched-catcher-repeats-the-protected-block). |
| `builtin-floor-log2` | Both satisfy the value assertions. Herd runs the instrumented ASL library body, while ACL2 implements the operation as a primitive. The extra internal accesses and decisions prevent graph equality. |
| `storage-array-read-negative`, `storage-array-read-past-end`, `storage-array-write-negative`, `storage-array-write-past-end`, `storage-slice-out-of-range` | ACL2 and native ASLRef raise `DE_BI`. Herd emits a normal raw candidate. For example, the negative array read leaves the invalid operation in a constraint on the result. |
| `builtin-sint-empty` | ACL2 and native ASLRef raise `DE_DAF` on the zero-width signed conversion. Herd returns zero. |
| `builtin-rounddown`, `builtin-roundtowardszero`, `builtin-roundup` | The graph backend rejects the real literal before comparison. The independent built-in tests check rounding results. |
| `memory-write-128` | The 128-bit store leaves an unresolved `ToAArch64` conversion in the graph. The comparator reports an unsupported operand. |

### Further ACL2–Herd graph differences

The seven fixtures below complete normally on both sides. Each produces a
`DIFF` in the default concrete comparison. They exercise cases where agreement
on values leaves a difference in the events, direct dependencies, or program order.

**Control outputs of a guard.** In [conditional-guard-choice](cases/conditional-guard-choice.asl),
both interpreters retain `p` and `q` as data sources for `if p then q else FALSE`.
The read of `p` controls the read of `q`, leaving only the latter to control
the outer arm. In [call-return-guard](cases/call-return-guard.asl), ACL2
explicitly selects the return read for both kinds of output. Herd also
uses the formal and return writes as control sources.
[ACL2 composition](../concurrent-interp.lisp) · [Herd control outputs](../../../herd/event.ml#L1150)

**Data dependencies in pattern matching.** ACL2 combines the subject and
matcher in parallel. In [pattern-literal](cases/pattern-literal.asl), the
read of `x` thus supplies the Boolean write even with an event-free matcher.
In [pattern-conditional-bound](cases/pattern-conditional-bound.asl), ACL2
uses both the subject and bound as sources for the result. Herd instead
connects the subject read to the guard read in the bound expression.
[Discussion of the pattern rule](../ConcurrentGraphAmbiguities.md#a-pattern-subject-supplies-data-to-the-computation-of-its-bounds)

**Program-order cycle in destructuring.** In
[destructure-shared-rhs](cases/destructure-shared-rhs.asl), `(a, b) = (x, 5)`
has one right-hand read and two writes. Both graphs have data edges from
the read of `x` to both writes. Herd's raw `po` relation also contains
both `read x → write a` and `write a → read x`, a cycle visible before
graph comparison. ACL2 orders the target writes without introducing that
reverse edge. ASLRef builds each component computation by projecting from
the same right-hand computation, then sequences the assignments. ACL2
threads the updated environment while reusing the right-hand output IDs.
[ASLRef destructuring](../../../asllib/Interpreter.ml#L962) · [Sequencing the targets](../../../asllib/Interpreter.ml#L1725) · [ACL2 prepared writes](../concurrent-interp.lisp)

**Unused width actual in a primitive.** In
[primitive-width-argument](cases/primitive-width-argument.asl), `convert{N}`
applies `UInt` to its `bits(N)` argument. Both return 5. ACL2 records a
read of `convert.N` for the width actual of `UInt` as well as the read
of the bitvector. Herd reads only the bitvector. Literal-width primitive
tests cannot reveal the extra read. ACL2 combines parameter and argument
graphs at primitive entry. The Herd backend's unsigned conversion ignores
the width computation (`~n:_`).
[ACL2 primitive inputs](../concurrent-interp.lisp#L680) · [aslgraph primitive](../../../herd/aslgraph.ml#L967)

**Arbitrary integer bounds.** In [arbitrary-bound-reads](cases/arbitrary-bound-reads.asl),
`first = 3` and `second = 5`. All three `aslgraph` modes evaluate both
bounds in parallel, so both reads supply the return write even when the
first bound accepts the value. Concrete mode checks membership, oracle
mode selects by index, and symbolic mode returns a fresh symbol. Ordinary
Herd omits the reads.
[Replay](../../../herd/aslgraph.ml#L377) · [Herd symbolic backend](../../../herd/ASLSem.ml#L211)

## What the comparison checks

- Full mode compares every emitted event, including multiplicity. The mapping
  preserves direction, identifier, value, function, and equality of call
  frames. Concrete memory events also carry address and access width.
  Allocation order and the numerical event and invocation IDs may differ.
- The same event mapping must preserve data and control edges and execution
  order. For order, we compare reachability in the union of ACL2's labeled ASL
  edges to reachability in Herd's `partial_po`. This choice captures intrinsic
  order introduced by Herd's binds. The comparator checks the data and control
  labels independently and also reports extra Herd intra-instruction order
  edges. The `--raw-records` option exports the relations before DOT rendering.
- `--body` compares the two induced graphs after removing accesses to
  `main.return-0`, including incident edges. This is a focused test of the
  remaining events. It still checks callee return slots, local accesses,
  and branch events. Branches are matched by event kind and their graph relationships;
  Herd pretty-prints the guard while ACL2 stores its AST and Boolean value. Neither mode checks normal return values separately, fragment
  output sets or memory-model relations. Each mode checks address-port membership
  with the same bijection used for events and edges.
- The supported cases use integer, boolean and bitvector
  local and global accesses, named record fields of these types, nested tuple
  values containing integers, bitvectors or booleans,
  and plain memory primitives with concrete addresses.
- By default the runner passes `--concrete` to aslgraph. Both interpreters
  consume the unsigned values from the fixture's `.reads` file in execution
  order. The comparator checks each concrete Herd read against that stream.
  For ASL `ARBITRARY`, the `.replay.json` sidecar supplies ACL2 oracle words
  in `oracle` and the corresponding ASL values in `arbitrary`. These are
  separate because ACL2's encoding depends on the ASL type. If a fixture
  mixes memory reads and arbitrary choices, `oracle` is the complete
  interleaved ACL2 word stream in dynamic order, including the memory words.
  Without an explicit `oracle`, the harness seeds ACL2 from `.reads`.
  It checks exact oracle consumption, including on dynamic errors. Herd
  still takes separate memory and arbitrary inputs.
  For example, `replay-branch` uses
  `{"oracle":[1],"arbitrary":[1],"symbols":{"S1":1}}`.
- Use `--herd-mode acl2-oracle` to give both interpreters the same list of
  integers, taken from `oracle` or, for memory-only fixtures, from `.reads`.
  Herd consumes the next word when it executes a memory read or a scalar
  `ARBITRARY`. An untaken branch consumes nothing. This mode needs no
  separate list of typed choices or expected memory reads. For example,
  replay `[2,256,1]` directly with
  `aslgraph7 --acl2-oracle --oracle-word 2 --oracle-word 256 --oracle-word 1 FILE`.
  For `integer{7,20..22}` the first word selects 21. An eight-bit memory
  read maps 256 to zero, and a boolean choice maps 1 to true. Missing
  and surplus words are replay errors.
- Use `--herd-mode symbolic` to exercise Herd's candidate generation and
  constraint handling. Here each memory read binds a fresh symbol, and the
  sidecar's `symbols` object binds additional free symbols by their raw Herd names.
  Each candidate gets fresh bindings. Every equation must agree with the
  same valuation, including branch predicates. Supported expressions include
  equality, ternary selection, ToBV and ToAArch64. Unsupported expressions
  report ERROR. An inconsistent candidate cannot satisfy the comparison.
  Global initialization and main share a concurrent graph context.
  Several coverage fixtures exercise features beyond these comparator capabilities.

## Outcomes and return boundaries

The runner first compares completion kinds. For an ASL dynamic error it
compares the specification error code (for example `DE_DAF` or `DE_LE`).
For an uncaught throw it compares the ASL exception type and the field names,
types and values of its payload. Payloads can contain nested records and arrays of integers, booleans and
bitvectors. The comparison preserves bitvector widths. Unclassified errors,
unsupported payloads, and tool failures report `ERROR`. Different completion
kinds, codes, or supported payloads report `DIFF`.

For an uncaught throw, each backend supplies the graph accumulated through
the throw. A pass requires matching type, payload, events, and relations.
Throwing executions use the full graph even with `--body`. A missing graph
record is a harness error. A caught throw that returns normally goes through
the usual normal graph comparison. Dynamic errors still use code-only
comparison and report `PASS ... (outcome only)`.

Use full mode to include the top-level return-slot events:

| Fixture | Boundary exercised |
| --- | --- |
| `forwarded-return` | A leaf result passes through a middle function to a binding in main. |
| `parallel-returns` | Two calls to the same function produce equal operands with separate scopes. |
| `independent-return` | An unrelated local write precedes a literal return. |
| `procedure-fallthrough`, `procedure-bare-return` | A procedure completes without producing a return value. |
| `throw-before-return`, `uncaught-return` | A throwing callee produces no normal result. Main catches the throw in the first case; the second checks the terminal type, payload, and graph through the throw. |

## Exception coverage

Run `python3 run.py cases/exception-*.asl cases/catch-rethrow.asl` for the
exception-focused cases. The existing loop, conditional, and call fixtures
also throw during evaluation of guards, arguments, or tuple components.

| Fixtures (after `exception-`) | Observable distinction |
| --- | --- |
| `try-continues`, `try-returns` | A normal body can fall through or return. Neither path enters a handler or the fallback. |
| `handler-selection`, `first-matching-handler`, `otherwise-continues` | Two types with identical field declarations still dispatch by type name. A later matching arm wins over a preceding mismatch; the first of two matching arms wins. The fallback sees a local written before the throw. |
| `unused-named-handler`, `named-binding-lifetime` | Binding the exception requires a read even if the handler ignores it. A continuing handler updates enclosing storage, and its binding name can be reused afterward. |
| `unmatched-unwinds`, `recursive-unwind` | An unmatched inner try and multiple invocations propagate to the caller. Marker statements after the throwing calls are skipped. |
| `fresh-identical-throws`, `nested-active-handlers` | Equal payloads from separate calls have distinct exception locations. After a nested catch, an outer handler can still explicitly throw its own original value. |
| `rethrow-preserves-fields`, `same-type-replacement`, `handler-replaces-throw`, `otherwise-throws` | Compare explicit rethrow with raising a new value of the same or a different type. A sibling handler does not intercept a throw from a selected handler. The mixed payload includes a negative integer, false, and a bitvector with leading zeros. |
| `payload-evaluation-throws`, `empty-uncaught` | If construction of a payload throws, the inner exception escapes construction. A zero-field exception still has a type and a synthetic write. |
| `body-error-bypasses-handler`, `handler-error-bypasses-outer` | A dynamic assertion error bypasses an enclosing catch, including its fallback. The runner checks the error code only. |

Synthetic exception events are matched by direction and typed payload, with
one consistent renaming of storage locations across reads and writes. Two
throws of the same value therefore remain distinguishable. Named handler
bindings use the ordinary local-access comparison. Both use the same field
names, types, and widths as the terminal payload comparison. The original `catch-rethrow` fixture also
compares global marker accesses. Its raw Herd graph includes an initializer
write because Herd records global initialization. A certified ACL2 regression
checks that an unmatched catcher propagates the incoming exception and graph,
and that a continuing named handler removes its binding while retaining a
write to enclosing storage. [ACL2 regression book](../concurrent-interp-tests.lisp)

## Original 11 fixtures before scalar return support

The body comparisons for empty execution, scalar declaration, dependent
assignment, overwrite, parallel operands, repeated reads, scalar return, and
a raw memory write agree. Three body comparisons expose implementation gaps:

| Fixture | Difference |
| --- | --- |
| `conditional.asl` | Herd emits a branching event for the condition. |
| `repeated-call.asl` | Herd emits formal argument writes and synthetic return-slot writes and reads for each invocation. |
| `memory-read.asl` | Both evaluators read the supplied value 42 at width 8. Herd also writes and reads the primitive's return slot. |

Full mode additionally exposes Herd's write and read of `main.return-0` in
each of those historical comparisons. The concurrent evaluator now emits the
scalar slot write in the ASL callee and the matching read at the call site,
including the harness call to `main`. Primitive result slots remain outstanding.

## Argument and tuple-result fragments

Run the feature fixtures in full mode with
`python3 run.py cases/argument-*.asl cases/tuple-*.asl`.
The runner checks labeled edges as well as events:
swapping two dependencies can leave all event labels and values identical.

| Fixtures (common prefix omitted) | What the full graph distinguishes |
| --- | --- |
| `argument-` fragments, surrounding-expression, conditional-fragment | A conditional actual with an evaluated guard and literal arms, multiple outputs for one actual, a literal with empty outputs, equal-valued reads from different locations, an unused formal, and an enclosing operand that must stay outside the call. |
| `argument-` nested-calls, procedure | Two sibling calls with distinct frames, swapped source names, and procedure formal writes even with no result. |
| `argument-` parameters, parameters-only, literal-parameter, shared-parameter-source | Separate actuals for two widths and two bitvectors, parameters with no ordinary arguments, a constant width, and two reads of one local split between the parameter and argument lists. |
| `tuple-` no-arguments, positional-fragments, mixed-widths | Callee-local inputs with no actuals, a constant result, multiple outputs for one component, independent equal values, reversed positions, and integer and bitvector slots. |
| `tuple-` leading-middle-discards, all-discard, component-calls | Skipping first, interior or all slots. A discarded component containing a call still evaluates its producer. See `tuple-call-results` for trailing discard. |
| `tuple-` call-declaration, assignment-swap, as-argument, nested-component | Binding by declaration, overwriting the same locals used as actuals, passing a tuple as one ordinary argument, and destructuring a nested component in a second declaration. |
| `tuple-` forwarded-call, stored-return, stored-mixed, mixed-return-paths | Returning a tuple-valued expression, including heterogeneous fields, and reaching both a syntactic tuple return and a stored-value return in the same function. |
| `tuple-` repeated-calls, recursive-call | Equal results from different invocations, consumption of different positions, and use of a caller local alongside a child result after recursion. |
| `argument-abrupt`, `tuple-abrupt-component`, `tuple-caught-then-retried` | A middle expression throws. The later marker call, normal result and consumer writes must be absent. The full comparison exposes differences in events retained before the throw. The caught case then consumes a fresh pair from a second invocation of the same function. |

The ASL `SReturn` rule dispatches on the *syntax* of the return expression.
In the checked-out Herd backend, `return (x, y);` writes two numbered slots.
Both `return saved;` and `return pair(x, y);` write one tuple-valued slot
when the expression produces a pair. Herd can read that slot more than once
during destructuring. For a direct tuple return with all positions discarded,
Herd emits the component writes and no slot reads. These distinctions matter
when reconciling the concurrent interface with ACL2's sequential singleton
list containing a tuple. [ASL rules](../../../asllib/doc/asl.spec)

## Conditional and loop boundaries

| Fixtures | What to inspect |
| --- | --- |
| `conditional-elsif-paths`, `conditional-no-else-merge` | An `elsif` guard call runs only after a false first guard. A false condition with no else leaves the old binding available after the join. |
| `conditional-expression-{skips,takes}-throw`, `conditional-guard-throws` | A throwing call makes evaluation of an unselected arm observable. A throw from the guard bypasses both statement arms. |
| `short-circuit-{and,or,implies}-paths` | Each operator skips one distinguishable probe call and executes two others, one returning false and one true. A downstream integer result consumes all three booleans. |
| `for-{to,downto}-{empty,singleton}`, `for-downto-cross-zero`, `for-bound-snapshot` | Reversed and equal endpoints in both directions, a descending loop through zero, and a body that changes the variable used to compute the end bound. An empty range still has index and guard events in Herd. |
| `while-exact-limit`, `repeat-exact-limit`, `while-zero-limit-false` | Guard calls expose the final failed while test and the first repeat test after the body. A false entry guard exits a while loop with limit zero. |
| `repeat-zero-limit`, `for-limit-exhausted`, `nested-loop-limit-reset` | The first repeat iteration needs budget. A for loop can exhaust its budget before reaching its endpoint. The inner while receives a fresh budget on each outer iteration. Dynamic-error comparisons check only the code. |
| `nested-loop-return`, `repeat-return-before-test`, `while-guard-throws`, `repeat-body-throws` | Return from an inner loop, return before the first until test, throw on a later while test, and a caught throw from a repeat body. Marker calls and subsequent reads expose which work took place. |

The ACL2 regression book evaluates both outcomes of a conditional whose arms
read distinct locations holding the same value. It checks the control edge
from the guard to the selected read and both events’ contribution to the result. [ACL2 regression book](../concurrent-interp-tests.lisp)

## Storage and structured operations

Run this group with `python3 run.py cases/storage-*.asl`. The fixtures use
readbacks, untouched siblings, or saved copies to expose partial writes. The
index helper leaves a call frame in the graph each time it runs.

The current ACL2 prepared assignment rule routes index and slice inputs
directly to the updated storage write. Herd also makes them feed reads in
the update and RHS. These intentional differences are covered by the
[assignment analysis](../ConcurrentGraphAmbiguities.md#ordered-data-composition-targets-the-inputs-of-the-right-graph).
Run `python3 run.py --architectural architectural/indexed-load.asl` to
see the effect after CAT projection. Both loads feed the store, but Herd
also gives the index load a data edge to the independent payload load.

| Fixtures (under `cases/`) | What they exercise |
| --- | --- |
| `storage-global-*` | Chained initializers, a global read inside an initializer call, and an array argument retained across a callee write to the source global. |
| `storage-array-*` | Empty, singleton, and runtime lengths, first and last indices, negative and one-past-end reads and writes, copy independence, separate index and payload dependencies, nested arrays, arrays of records, and preservation of the old value when the RHS throws. |
| `storage-record-*`, `storage-collection-*`, `storage-accessor-bitfield` | Equal-valued constructor inputs in reversed field order, record copies, reversed multi-field readback with unequal widths, preserved siblings, slices nested inside fields, and a bitfield update through a getter and setter. Collection field locations are compared individually. |
| `storage-slice-*` | Computed ranges and widths, signed integer slicing, disjoint and repeated bit positions, overlapping writes, out-of-range slices, and zero-width reads starting inside and just past the word. |
| `storage-destructure-prepared-index`, `storage-discard-evaluates-rhs` | An earlier tuple destination changes the variable used by a later index. A discarded assignment has an observable RHS call. |
| `storage-two-target-indices`, `storage-mixed-target-selectors` | Independent destinations, an intervening discard, and an earlier write to the old index. Each selector supplies only the corresponding write. |
| `storage-index-after-call` | An RHS function writes the global used as the index. The index observes the new value. Herd adds a backward data edge to the function's write. |
| `storage-pattern-range-endpoints`, `storage-*-type*` | Inclusive and reversed ranges, dynamic integer bounds, and a failed tuple type check in a discarded component. The two `storage-*-all-bounds` cases put a matching alternative first so that reads from later alternatives remain observable. |

For the four invalid array accesses, the out-of-range bit read, and the
zero-width read starting just past the word, standalone ASLRef reports
`DE_BI`. Use that result when interpreting differences with Herd.

## Additional language coverage

The failure fixtures deliberately have reachable dynamic errors. See the replay sidecars for concrete integer choices.

| Fixtures (under `cases/`) | Behavior to inspect |
| --- | --- |
| `tuple-call-results`, `tuple-declaration` | Independent inputs, per-result dependencies, a discarded result, and a consumer of just the second binding. |
| `recursive-call-frames`, `global-and-call-scope` | Nested invocation identities, restoration of caller locals, shared global writes, and a global initializer that reads another global. |
| `indexed-assignment`, `slice-assignment` | Evaluation of an index or slice bound during an update, independently read replacement data, and a subsequent readback. |
| `record-update`, `collection-fields` | A field update preserving a sibling field, and a multi-field collection write followed by a read in reversed field order. |
| `short-circuit-taken`, `short-circuit-skipped`, `conditional-consumer` | A side-effecting RHS, an untaken statement arm, and a selected expression whose result feeds another binding. |
| `for-two-iterations`, `while-zero-trip`, `repeat-once` | Index updates, repeated access identities, and placement of a loop test relative to the first body execution. |
| `early-return`, `catch-rethrow` | A nested return, a write before a throw, skipped fallthrough, and a named handler that throws the caught value to its caller. |
| `assertion-failure`, `loop-limit-exhausted` | Dynamic error codes for a failed assertion and an exhausted loop limit. |
| `pattern-and-type-bound`, `arbitrary-branch` | Dependencies from a conversion bound and a range pattern, and control flow consuming a nondeterministic choice. |
| `memory-address-and-data` | Independent local reads supply the address and data of an 8-bit store. The comparison checks which source belongs to the address port. |

To check fixture syntax and typing from this directory:

```sh
for f in cases/*.asl; do
    ../../../_build/default/asllib/aslref.exe --no-exec memory-primitives.asl "$f" || exit 1
done
```

### ASLRef built-in primitives

The `builtin-*.asl` fixtures use the six primitives registered by native
ASLRef. They assert expected values for signed and unsigned bitvector
conversion, base-two logarithms and all three rounding directions. Negative
cases cover a zero-width signed operand and nonpositive logarithm arguments.
The signed-width error uses a parameterized helper so it reaches execution.

Run `python3 -B -m unittest test_builtins` to check native outcomes and the
ACL2 rounding results independently of Herd's support for real values.
Run `python3 run.py cases/builtin-*.asl` to compare execution graphs.


A fixture can supply extra ACL2-side ASLRef arguments in a sibling
`.aslref-args.json` file. Each string in the JSON array is one argument,
including any spaces. Only `builtin-floor-log2.asl` supplies
`["--no-primitives"]`, so its normal comparison executes the ASL library
body on both sides. The zero and negative fixtures use the default primitives.
