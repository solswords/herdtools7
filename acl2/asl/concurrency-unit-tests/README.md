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
process. Temporary AST files are removed after the run by default. Add `--keep-output`
to retain the typed AST, ACL2 input and log, Herd raw records, and each tool's
stderr. The runner prints the new output directory under the working directory.
Each case has its own numbered subdirectory, including cases that fail. Add a `.asl` file to
`cases/` to include it in both suite runs. For a simple raw read, put the
unsigned concrete value in a sibling `.reads` file, as in `memory-read.asl`.
The ASL memory primitive declarations give ASLRef the signatures. Both graph
evaluators dispatch these names to their respective memory implementations.

`PASS` means the selected comparison found an isomorphism. `DIFF` reports
a semantic difference. `ERROR` reports a tool failure or unsupported input.
Both DIFF and ERROR give a nonzero exit status. Known differences remain
visible and fail the comparison.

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
  and branch events. Neither mode checks normal return values separately, fragment
  output sets, register ports, or memory-model relations.
- The supported cases use a single raw candidate, integer and bitvector
  local accesses, and plain memory primitives with concrete addresses. For
  the read fixture, a supplied integer binds the fresh Herd read symbol and
  its `ToBV` constraint determines the bitvector written to the return slot.
  The runner rejects unsupported constraints and actions. Programs depending
  on symbolic branches or a general constraint solver are outside this suite.
  Global declaration initialization uses the existing sequential ACL2 helper.
  Several coverage fixtures exercise features beyond these comparator capabilities.

## Outcomes and return boundaries

The runner first compares completion kinds. For an ASL dynamic error it
compares the specification error code (for example `DE_DAF` or `DE_LE`).
For an uncaught throw it compares the ASL exception type and the field names,
types and values of its payload. Flat records of integers, booleans and
bitvectors are supported, including bitvector widths. Unclassified errors,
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

## Results from the original 11 fixtures

The body comparisons for empty execution, scalar declaration, dependent
assignment, overwrite, parallel operands, repeated reads, scalar return, and
a raw memory write agree. Three body comparisons expose implementation gaps:

| Fixture | Difference |
| --- | --- |
| `conditional.asl` | Herd emits a branching event for the condition. |
| `repeated-call.asl` | Herd emits formal argument writes and synthetic return-slot writes and reads for each invocation. |
| `memory-read.asl` | Both evaluators read the supplied value 42 at width 8. Herd also writes and reads the primitive's return slot. |

Full mode additionally exposes Herd's write and read of `main.return-0` in
each of those fixtures. The full-mode failures are expected at the current stage of
the ACL2 interpreter.

## Additional language coverage

The failure fixtures deliberately have reachable dynamic errors. Replay of
a chosen ASL `ARBITRARY` value remains outside the runner's supported inputs.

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
| `memory-address-and-data` | Independent local reads supply the address and data of an 8-bit store. Checking Herd's address-port classification requires additional comparator support. |

To check fixture syntax and typing from this directory:

```sh
for f in cases/*.asl; do
    ../../../_build/default/asllib/aslref.exe --no-exec "$f" || exit 1
done
```
