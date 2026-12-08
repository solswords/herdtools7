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
process. Temporary AST files are removed after the run. Add a `.asl` file to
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
  and branch events. Neither mode checks result values separately, fragment
  output sets, register ports, or memory-model relations.
- The supported cases use a single raw candidate, integer and bitvector
  local accesses, and plain memory primitives with concrete addresses. For
  the read fixture, a supplied integer binds the fresh Herd read symbol and
  its `ToBV` constraint determines the bitvector written to the return slot.
  The runner rejects unsupported constraints and actions. Programs depending
  on symbolic branches or a general constraint solver are outside this suite.
  Global declaration initialization uses the existing sequential ACL2 helper.
  The fixtures use local declarations.

## Current findings

The body comparisons for empty execution, scalar declaration, dependent
assignment, overwrite, parallel operands, repeated reads, scalar return, and
a raw memory write agree. Three body comparisons expose implementation gaps:

| Fixture | Difference |
| --- | --- |
| `conditional.asl` | Herd emits a branching event for the condition. |
| `repeated-call.asl` | Herd emits formal argument writes and synthetic return-slot writes and reads for each invocation. |
| `memory-read.asl` | Both evaluators read the supplied value 42 at width 8. Herd also writes and reads the primitive's return slot. |

Full mode additionally exposes Herd's write and read of `main.return-0` in
every fixture. The full-mode failures are expected at the current stage of
the ACL2 interpreter.
