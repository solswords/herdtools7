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


@dataclass(frozen=True)
class Outcome:
    kind: str
    detail: str = ""
    fields: tuple = ()


def herd_exception_fields(text):
    fields = []
    for item in text.removesuffix(",").split(",") if text else []:
        name, value = item.split(":", 1)
        if re.fullmatch(r"-?\d+", value):
            typed = ("int", int(value))
        elif value in ("TRUE", "FALSE"):
            typed = ("bool", value)
        elif re.fullmatch(r"'[01]*'", value):
            typed = ("bits", len(value)-2, int(value[1:-1] or "0", 2))
        else:
            raise ValueError(f"unsupported exception field: {item}")
        fields.append((name, typed))
    return tuple(sorted(fields))


def herd_result(binary, source, output=None):
    lines = execute([binary, "--raw-records", str(source)], cwd=ROOT, output=output).splitlines()
    return parse_herd_result(lines)


def parse_herd_result(lines):
    if len(lines) == 1 and lines[0].startswith("outcome\t"):
        _, kind, detail = lines[0].split("\t", 2)
        if kind == "error" and re.fullmatch(r"DE_[A-Z]+", detail):
            return Outcome(kind, detail), []
        raise ValueError(f"unsupported Herd outcome: {lines[0]}")
    if lines[:1] != ["candidate\t0"] or lines[-1:] != ["end"] or "end" in lines[1:-1]:
        raise ValueError("expected one complete raw Herd candidate")
    records = lines[1:-1]
    if records and records[0].startswith("outcome\tthrow\t"):
        detail = records[0].split("\t", 2)[2]
        match = re.fullmatch(r"([\w-]+) \{(.*)\}", detail)
        if not match:
            raise ValueError(f"unsupported thrown value: {detail}")
        return Outcome("throw", match[1], herd_exception_fields(match[2])), records[1:]
    return Outcome("normal"), records


def tuple_value(text):
    def component(value):
        if isinstance(value, bool):
            return ("bool", value)
        if isinstance(value, dict) and set(value) == {"bits"}:
            width, bits = value["bits"]
            if type(width) is int and type(bits) is int and 0 <= bits and bits.bit_length() <= width:
                return (width, bits)
            raise ValueError(f"invalid bitvector: {value!r}")
        if type(value) is int:
            return value
        if isinstance(value, list):
            return ("tuple", tuple(component(item) for item in value))
        raise ValueError(f"unsupported tuple component: {value!r}")

    items = json.loads(text)
    if not isinstance(items, list):
        raise ValueError(f"expected a tuple: {text}")
    return component(items)


def herd_graph(lines, reads):
    g = Graph()
    records = [line.split("\t") for line in lines]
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
        if value in ("TRUE", "FALSE"):
            return ("bool", value == "TRUE")
        if value.startswith("{") and ":" in value and value.endswith("}"):
            return ("record", herd_exception_fields(value[1:-1]))
        if value.startswith("{"):
            # Herd also prints positional tuple values with braces.
            items = value.replace("{", "[").replace("}", "]")
            items = items.replace("TRUE", "true").replace("FALSE", "false")
            items = re.sub(r"'([01]*)'", lambda m: json.dumps(
                {"bits": [len(m[1]), int(m[1] or "0", 2)]}), items)
            return tuple_value(items)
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
            elif thrown := re.fullmatch(r"([RW])0:thrown-(\d+)=\{(.*)\}", action):
                g.add(int(i), (thrown[1], "@thrown", int(thrown[2]), "exception",
                               herd_exception_fields(thrown[3])))
            elif shared := re.fullmatch(r"([RW])0:(\w+)=(.+)", action):
                g.add(int(i), (shared[1], "@global", 0, shared[2], parse_value(shared[3])))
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


def acl_result(args, source, tmp, reads):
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
     (- (unit-print-outcome res))
     (- (cw "UNIT-END~%")))
  (mv nil orac))
'''
    if args.keep_output:
        (tmp / "input.lsp").write_text(script)
    out = execute([args.acl2], input=script, cwd=ASL,
                  output=tmp / "acl2.log" if args.keep_output else None,
                  env={**os.environ, "ACL2_PROJECTS": str(ASL / "PROJECT_DIRS")})
    chunk = re.search(r"^UNIT-BEGIN\n(.*?)^UNIT-END$", out, re.M | re.S)
    if "ACL2 Error" in out or not chunk:
        raise ValueError(f"ACL2 evaluation failed:\n{out[-3000:]}")
    records, marker, terminal = chunk[1].partition("OUTCOME ")
    if not marker:
        raise ValueError(f"missing ACL2 outcome: {chunk[1][-1000:]}")
    lines = terminal.splitlines()
    if lines[0].startswith("error "):
        match = re.match(r"error (DE_[A-Z]+):", lines[0])
        if not match:
            raise ValueError(f"unclassified ACL2 error: {terminal.strip()}")
        return Outcome("error", match[1]), []
    graph_lines = records.splitlines()
    if graph_lines[:1] != ["UNIT-GRAPH"]:
        raise ValueError("missing ACL2 graph for completed or throwing execution")
    if lines == ["normal"]:
        return Outcome("normal"), graph_lines[1:]
    if lines[0].startswith("throw "):
        return Outcome("throw", lines[0][6:], acl_record_fields(lines[1:])), graph_lines[1:]
    raise ValueError(f"unsupported ACL2 outcome: {terminal.strip()}")


def acl_record_fields(lines):
    fields = []
    for line in lines:
        parts = line.split()
        if len(parts) < 4 or parts[0] != "FIELD":
            raise ValueError(f"unsupported ACL2 record field: {line}")
        _, name, kind, *values = parts
        if kind == "bool" and values in (["TRUE"], ["FALSE"]):
            typed = (kind, values[0])
        elif (kind == "bits" and len(values) == 2) or (kind == "int" and len(values) == 1):
            typed = (kind, *map(int, values))
        else:
            raise ValueError(f"unsupported ACL2 record field: {line}")
        fields.append((name, typed))
    return tuple(sorted(fields))


def acl_graph(lines):
    lines = iter(lines)
    g = Graph()
    for line in lines:
        fields = line.split()
        if not fields:
            continue
        if fields[0] == "ASL-NODE":
            _, i, d, fn, scope, name, value = fields
            g.add(int(i), (d, fn, int(scope), name, int(value)))
        elif fields[0] == "ASL-BOOL":
            _, i, d, fn, scope, name, value = fields
            if value not in ("TRUE", "FALSE"):
                raise ValueError(f"invalid boolean: {value}")
            g.add(int(i), (d, fn, int(scope), name, ("bool", value == "TRUE")))
        elif fields[0] == "ASL-RECORD":
            _, i, d, fn, scope, name = fields
            items = []
            for item in lines:
                if item == "END-RECORD":
                    break
                items.append(item)
            else:
                raise ValueError("unterminated ACL2 record")
            g.add(int(i), (d, fn, int(scope), name, ("record", acl_record_fields(items))))
        elif fields[0] == "ASL-TUPLE":
            _, i, d, fn, scope, name, value = fields
            g.add(int(i), (d, fn, int(scope), name, tuple_value(value)))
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


def compare_results(acl, herd, reads, body):
    a_result, a_records = acl
    h_result, h_records = herd
    if a_result != h_result:
        return f"outcome ACL2 {a_result}; Herd {h_result}"
    if a_result.kind == "error":
        return None
    a, h = acl_graph(a_records), herd_graph(h_records, reads)
    return compare(a.body(), h.body()) if body and a_result.kind == "normal" else compare(a, h)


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
                a = acl_result(args, source.resolve(), Path(tmp), reads)
                h = herd_result(args.aslgraph, source.resolve(),
                               Path(tmp) / "herd.tsv" if args.keep_output else None)
            diff = compare_results(a, h, reads, args.body)
            status = "DIFF" if diff else "PASS"
            if not diff and a[0].kind == "error":
                diff = f"matching {a[0].kind} {a[0].detail} (outcome only)"
        except (ValueError, OSError, KeyError, subprocess.TimeoutExpired) as error:
            status, diff = "ERROR", str(error)
        print(f"{status} {source.name}" + (f"  {diff}" if diff else ""), flush=True)
        failures += status != "PASS"
    return int(bool(failures))


if __name__ == "__main__":
    raise SystemExit(main())
