#!/usr/bin/env python3
"""Compare concrete ACL2 and raw Herd event graphs for small ASL programs."""
import argparse
import json
from contextlib import nullcontext
from collections import Counter
from dataclasses import dataclass, field
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ASL = HERE.parent
ROOT = ASL.parents[1]


@dataclass
class Graph:
    # (direction, function, dynamic invocation, identifier, concrete value)
    nodes: dict = field(default_factory=dict)
    edges: set = field(default_factory=set)

    def add(self, key, label):
        if key in self.nodes:
            raise ValueError(f"duplicate event {key}")
        self.nodes[key] = label

    def validate(self):
        for a, _, b in self.edges:
            if a not in self.nodes or b not in self.nodes:
                raise ValueError(f"unknown endpoint in {a} -> {b}")

    def body(self):
        nodes = {i: n for i, n in self.nodes.items()
                 if not (n[1] == "main" and n[3] == "return-0")}
        return Graph(nodes, {(a, r, b) for a, r, b in self.edges if a in nodes and b in nodes})


def reachability(edges):
    result = set(edges)
    while True:
        expanded = result | {(a, d) for a, b in result for c, d in result if b == c}
        if expanded == result:
            return result
        result = expanded


def compare(acl, herd):
    # Herd's partial_po includes intrinsic ordering, including data binds.
    # ACL2 labels the generating constraints po, data, or ctrl.
    def relations(g, is_acl):
        order = {(a, b) for a, r, b in g.edges if is_acl or r == "po"}
        return ({(a, r, b) for a, r, b in g.edges if r != "po"}
                | {(a, "before", b) for a, b in reachability(order)})

    def label(n):
        return n[:2] + n[3:]

    inventory = Counter(map(label, acl.nodes.values()))
    other = Counter(map(label, herd.nodes.values()))
    if inventory != other:
        return f"events only in ACL2 {dict(inventory-other)}; only in Herd {dict(other-inventory)}"

    left, right = relations(acl, True), relations(herd, False)
    options = {a: [b for b, m in herd.nodes.items() if label(n) == label(m)]
               for a, n in acl.nodes.items()}
    keys = sorted(options, key=lambda a: len(options[a]))

    def search(mapping):
        if len(mapping) == len(keys):
            return {(mapping[a], r, mapping[b]) for a, r, b in left} == right
        a = keys[len(mapping)]
        for b in options[a]:
            if b in mapping.values():
                continue
            # One bijection for events and one consistent injection for call frames.
            scope = acl.nodes[a][1:3]
            target = herd.nodes[b][1:3]
            if any((acl.nodes[x][1:3] == scope) != (herd.nodes[y][1:3] == target)
                   for x, y in mapping.items()):
                continue
            extended = {**mapping, a: b}
            if any((extended[x], r, extended[y]) not in right
                   for x, r, y in left if x in extended and y in extended):
                continue
            if search(extended):
                return True
        return False

    if not search({}):
        return f"no scope- and edge-preserving bijection; ACL2 {sorted(left)}; Herd {sorted(right)}"
    return None


def execute(argv, *, output=None, **kwargs):
    if output is None:
        p = subprocess.run(argv, capture_output=True, text=True, timeout=120, **kwargs)
    else:
        errors = output.with_suffix(".stderr")
        with output.open("w") as stdout, errors.open("w") as stderr:
            p = subprocess.run(argv, stdout=stdout, stderr=stderr, text=True, timeout=120, **kwargs)
        if p.returncode:
            detail = errors.read_text() or output.read_text()
            raise ValueError(f"{argv[0]} exited {p.returncode}: {detail[-3000:]}")
        return output.read_text()
    if p.returncode:
        raise ValueError(f"{argv[0]} exited {p.returncode}: {(p.stderr or p.stdout)[-3000:]}")
    return p.stdout


def memory_reads(source):
    path = source.with_suffix(".reads")
    return [int(s, 0) for s in path.read_text().split()] if path.exists() else []


def herd_graph(binary, source, reads, output=None):
    lines = execute([binary, "--raw-records", str(source)], cwd=ROOT, output=output).splitlines()
    if lines[:1] != ["candidate\t0"] or lines[-1:] != ["end"]:
        raise ValueError("expected one complete raw Herd candidate")
    g = Graph()
    records = [line.split("\t") for line in lines[1:-1]]
    supplied = iter(reads)
    symbols = {}
    memory = {}
    for record in records:
        if record[0] != "memory":
            continue
        _, i, size, action = record
        match = re.fullmatch(r"([RW])\['([01]+)'\]=(-?\d+|S\d+)", action)
        if not match:
            raise ValueError(f"unsupported memory access: {action}")
        d, addr, value = match.groups()
        width = int(size)
        if d == "R":
            concrete = next(supplied, None)
            if concrete is None or not 0 <= concrete < (1 << width):
                raise ValueError("missing or out-of-range concrete read")
            if not value.startswith("S") or value in symbols:
                raise ValueError("expected a fresh symbolic read value")
            symbols[value] = concrete
        memory[int(i)] = (d, int(addr, 2), width, value)
    if next(supplied, None) is not None:
        raise ValueError("unused concrete read on Herd side")

    # Deliberately small constraint language. Reject unknown constraints,
    # even if their symbols do not occur in a displayed action.
    for record in records:
        if record[0] != "constraints":
            continue
        constraint = json.loads(record[1])
        m = re.fullmatch(r"(S\d+):=ToBV(\d+)\((S\d+)\)", constraint)
        if not m or m[3] not in symbols or m[1] in symbols:
            raise ValueError(f"unsupported Herd constraint: {constraint}")
        width = int(m[2])
        symbols[m[1]] = (width, symbols[m[3]] % (1 << width))

    def parse_value(value):
        if value in symbols:
            return symbols[value]
        if re.fullmatch(r"'[01]+'", value):
            return (len(value) - 2, int(value[1:-1], 2))
        return int(value)

    for fields in records:
        if fields[0] == "constraints":
            continue
        if fields[0] == "memory":
            i = int(fields[1])
            d, addr, width, value = memory[i]
            g.add(i, (d, "@memory", 0, addr, (width, parse_value(value))))
        elif fields[0] == "node":
            _, i, action = fields
            m = re.fullmatch(r"([RW])0:([\w-]+)\.(\d+)\.([\w-]+)=(.+)", action)
            if m:
                d, fn, scope, name, value = m.groups()
                g.add(int(i), (d, fn, int(scope), name, parse_value(value)))
            elif action.startswith("Branching("):
                g.add(int(i), ("branch", "", 0, action, None))
            else:
                raise ValueError(f"unsupported Herd action: {action}")
        elif fields[0] == "edge":
            _, a, r, b = fields
            g.edges.add((int(a), r, int(b)))
        else:
            raise ValueError(f"unsupported candidate record: {fields}")
    g.validate()
    return g


def lisp_string(path):
    return '"' + str(path).replace('\\', '\\\\').replace('"', '\\"') + '"'


def acl_graph(args, source, tmp, reads):
    ast = tmp / "ast.lsp"
    command = [args.aslref, "--print-lisp", "--no-exec", str(source)]
    if args.keep_output:
        execute(command, output=ast)
    else:
        ast.write_text(execute(command))
    script = f'''
(include-book "portcullis")
(in-package "ASL")
(ld {lisp_string(HERE / "driver.lsp")} :ld-error-action :error)
(read-ast-file-into-globals {lisp_string(ast)})
(set-inhibit-output-lst (quote (warning)))
(b* ((- (cw "~%UNIT-BEGIN~%"))
     ((mv res orac) (unit-run (@ :static-env) (@ :ast) (quote ({" ".join(map(str, reads))})) orac))
     (- (cw "UNIT-END ~x0~%" res)))
  (mv nil orac))
'''
    if args.keep_output:
        (tmp / "input.lsp").write_text(script)
    out = execute([args.acl2], input=script, cwd=ASL,
                  output=tmp / "acl2.log" if args.keep_output else None,
                  env={**os.environ, "ACL2_PROJECTS": str(ASL / "PROJECT_DIRS")})
    chunk = re.search(r"^UNIT-BEGIN\n(.*?)^UNIT-END \(:EV_NORMAL :UNIT-COMPLETE\)", out, re.M | re.S)
    if "ACL2 Error" in out or not chunk:
        raise ValueError(f"ACL2 evaluation failed:\n{out[-3000:]}")
    g = Graph()
    for line in chunk[1].splitlines():
        fields = line.split()
        if not fields:
            continue
        if fields[0] == "ASL-NODE":
            _, i, d, fn, scope, name, value = fields
            g.add(int(i), (d, fn, int(scope), name, int(value)))
        elif fields[0] == "ASL-BITS":
            _, i, d, fn, scope, name, width, value = fields
            g.add(int(i), (d, fn, int(scope), name, (int(width), int(value))))
        elif fields[0] == "ASL-MEMORY":
            _, i, d, addr, width, value = fields
            g.add(int(i), (d, "@memory", 0, int(addr), (int(width), int(value))))
        elif fields[0] == "ASL-EDGE":
            _, a, r, b = fields
            g.edges.add((int(a), {":ASLDATA": "data", ":ASLPO": "po", ":ASLCTRL": "ctrl"}[r], int(b)))
        else:
            raise ValueError(f"unexpected ACL2 record: {line}")
    g.validate()
    return g


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("files", nargs="*", type=Path)
    p.add_argument("--body", action="store_true", help="compare the induced graph without main's return slot")
    p.add_argument("--keep-output", action="store_true",
                   help="retain per-case files in a new directory under the current directory")
    p.add_argument("--acl2", default=os.getenv("ACL2", str(ROOT.parent / "acl2/saved_acl2")))
    p.add_argument("--aslref", default=str(ROOT / "_build/default/asllib/aslref.exe"))
    p.add_argument("--aslgraph", default=str(ROOT / "_build/default/herd/aslgraph.exe"))
    args = p.parse_args()
    failures = 0
    sources = args.files or sorted((HERE / "cases").glob("*.asl"))
    if args.keep_output:
        root = Path(tempfile.mkdtemp(prefix="asl-test-output-", dir=Path.cwd()))
        print(f"Output directory: {root}", flush=True)
    for index, source in enumerate(sources, 1):
        try:
            if args.keep_output:
                directory = root / f"{index:03d}-{source.stem}"
                directory.mkdir()
                workdir = nullcontext(directory)
            else:
                workdir = tempfile.TemporaryDirectory()
            with workdir as tmp:
                reads = memory_reads(source)
                a = acl_graph(args, source.resolve(), Path(tmp), reads)
                h = herd_graph(args.aslgraph, source.resolve(), reads,
                               Path(tmp) / "herd.tsv" if args.keep_output else None)
            diff = compare(a.body(), h.body()) if args.body else compare(a, h)
            status = "DIFF" if diff else "PASS"
        except (ValueError, OSError, KeyError, subprocess.TimeoutExpired) as error:
            status, diff = "ERROR", str(error)
        print(f"{status} {source.name}" + (f"  {diff}" if diff else ""), flush=True)
        failures += status != "PASS"
    return int(bool(failures))


if __name__ == "__main__":
    raise SystemExit(main())
