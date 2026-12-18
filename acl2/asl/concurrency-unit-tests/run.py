#!/usr/bin/env python3
"""Compare raw or architectural ACL2 and Herd event graphs for small ASL programs."""
import argparse
import json
from concurrent.futures import ThreadPoolExecutor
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

    address_ports: set = field(default_factory=set)

    def add(self, key, label):
        if key in self.nodes:
            raise ValueError(f"duplicate event {key}")
        self.nodes[key] = label

    def validate(self):
        if self.address_ports - self.nodes.keys():
            raise ValueError("unknown address port")
        for a, _, b in self.edges:
            if a not in self.nodes or b not in self.nodes:
                raise ValueError(f"unknown endpoint in {a} -> {b}")

    def body(self):
        nodes = {i: n for i, n in self.nodes.items()
                 if not (n[1] == "main" and n[3] == "return-0")}
        return Graph(nodes, {(a, r, b) for a, r, b in self.edges if a in nodes and b in nodes},
                     self.address_ports.intersection(nodes))


def reachability(edges):
    successors = {}
    for a, b in edges:
        successors.setdefault(a, set()).add(b)
    result = set()
    for start, neighbors in successors.items():
        pending = list(neighbors)
        reached = set()
        while pending:
            target = pending.pop()
            if target not in reached:
                reached.add(target)
                pending.extend(successors.get(target, ()))
        result.update((start, target) for target in reached)
    return result


def compare(acl, herd, *, architectural=False):
    # Herd's partial_po includes intrinsic ordering, including data binds.
    # ACL2 labels the generating constraints po, data, or ctrl.
    def relations(g, is_acl):
        if architectural:
            return g.edges
        order = {(a, b) for a, r, b in g.edges if is_acl or r == "po"}
        return ({(a, r, b) for a, r, b in g.edges if r != "po"}
                | {(a, "before", b) for a, b in reachability(order)})

    def label(n):
        return n[:2] + n[3:]

    inventory = Counter(map(label, acl.nodes.values()))
    other = Counter(map(label, herd.nodes.values()))
    if inventory != other:
        return f"events only in ACL2 {dict(inventory-other)}; only in Herd {dict(other-inventory)}"

    acl_ports = Counter(label(acl.nodes[i]) for i in acl.address_ports)
    herd_ports = Counter(label(herd.nodes[i]) for i in herd.address_ports)
    if acl_ports != herd_ports:
        return f"address ports only in ACL2 {dict(acl_ports-herd_ports)}; only in Herd {dict(herd_ports-acl_ports)}"

    left, right = relations(acl, True), relations(herd, False)
    # Straight-line execution often determines the entire mapping by rank.
    left_rank = Counter(b for _, r, b in left if r == "before")
    right_rank = Counter(b for _, r, b in right if r == "before")
    options = {a: [b for b, m in herd.nodes.items() if left_rank[a] == right_rank[b] and label(n) == label(m)
                        and (a in acl.address_ports) == (b in herd.address_ports)]
               for a, n in acl.nodes.items()}
    if all(len(bs) == 1 for bs in options.values()):
        mapping = {a: bs[0] for a, bs in options.items()}
        frames = {(acl.nodes[a][1:3], herd.nodes[b][1:3]) for a, b in mapping.items()}
        if (len(set(mapping.values())) == len(mapping)
                and len(frames) == len({a for a, _ in frames}) == len({b for _, b in frames})
                and {(mapping[a], r, mapping[b]) for a, r, b in left} == right):
            return None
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
    if not text:
        return ()
    kind, fields = herd_aggregate("{" + text + "}")
    if kind != "record":
        raise ValueError(f"expected named fields: {text}")
    return fields


def field_value(value):
    if type(value) is int:
        return ("int", value)
    if value[0] == "bool":
        return ("bool", "TRUE" if value[1] else "FALSE")
    if type(value[0]) is int:
        return ("bits", *value)
    return value


def herd_aggregate(text):
    tokens = re.findall(r"'[01]*'|-?\w+|[{},:]|.", text)
    pos = 0

    def read():
        nonlocal pos
        token = tokens[pos]
        pos += 1
        if token == "{":
            named = tokens[pos + 1:pos + 2] == [":"]
            items = []
            while tokens[pos] != "}":
                if named:
                    name = tokens[pos]
                    if tokens[pos + 1] != ":":
                        raise ValueError(f"expected a field in {text}")
                    pos += 2
                    items.append((name, field_value(read())))
                else:
                    items.append(read())
                if tokens[pos] == "}":
                    break
                if tokens[pos] != ",":
                    raise ValueError(f"expected a comma in {text}")
                pos += 1
            pos += 1
            return ("record", tuple(sorted(items))) if named else ("tuple", tuple(items))
        if token.startswith("'"):
            return (len(token)-2, int(token[1:-1] or "0", 2))
        if token in ("TRUE", "FALSE"):
            return ("bool", token == "TRUE")
        return int(token)

    try:
        value = read()
    except IndexError as error:
        raise ValueError(f"incomplete Herd aggregate: {text}") from error
    if pos != len(tokens):
        raise ValueError(f"trailing data in {text}")
    return value


def herd_result(binary, source, output=None, *, concrete=False, reads=(), arbitrary=(), oracle=None, architectural=False):
    command = [binary, "--cat-records" if architectural else "--raw-records"]
    if oracle is not None:
        command.append("--acl2-oracle")
        for word in oracle:
            command.extend(["--oracle-word", str(word)])
    elif concrete:
        command.append("--concrete")
        for value in reads:
            command.extend(["--read", str(value)])
        for value in arbitrary:
            command.extend(["--arbitrary", str(value)])
    lines = execute([*command, str(source)], cwd=ROOT, output=output).splitlines()
    if lines[:1] != ["candidate\t0"]:
        return [parse_herd_result(lines)]
    candidates = []
    start = 0
    for end, line in enumerate(lines):
        if line == "end":
            if lines[start] != f"candidate\t{len(candidates)}":
                raise ValueError("invalid Herd candidate sequence")
            candidates.append(parse_herd_result(["candidate\t0", *lines[start+1:end+1]]))
            start = end + 1
    if start != len(lines) or not candidates:
        raise ValueError("incomplete Herd candidates")
    if concrete and len(candidates) != 1:
        raise ValueError(f"expected one concrete Herd candidate, got {len(candidates)}")
    return candidates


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


def acl_component(value):
    if isinstance(value, bool):
        return ("bool", value)
    if isinstance(value, dict) and set(value) == {"bits"}:
        width, bits = value["bits"]
        if type(width) is int and type(bits) is int and 0 <= bits and bits.bit_length() <= width:
            return (width, bits)
        raise ValueError(f"invalid bitvector: {value!r}")
    if isinstance(value, dict) and set(value) == {"fields"}:
        return ("record", tuple(sorted((name, field_value(acl_component(item)))
                                       for name, item in value["fields"])))
    if type(value) is int:
        return value
    if isinstance(value, list):
        return ("tuple", tuple(acl_component(item) for item in value))
    raise ValueError(f"unsupported tuple component: {value!r}")


def tuple_value(text):
    items = json.loads(text)
    if not isinstance(items, list):
        raise ValueError(f"expected a tuple: {text}")
    return acl_component(items)


class InconsistentCandidate(ValueError):
    """A concrete replay contradicts an equation of this candidate."""


def replay_operand(token, symbols):
    if token in ("TRUE", "FALSE"):
        return ("bool", token == "TRUE")
    if re.fullmatch(r"-?\d+", token):
        return int(token)
    if re.fullmatch(r"'[01]*'", token):
        return (len(token) - 2, int(token[1:-1] or "0", 2))
    if re.fullmatch(r"S\d+", token):
        return symbols[token]
    raise ValueError(f"unsupported symbolic operand: {token}")


def replay_expression(expr, symbols):
    if m := re.fullmatch(r"(ToBV\d+|ToAArch64)\((S\d+)\)", expr):
        operand = symbols[m[2]]
        if m[1] == "ToAArch64" and isinstance(operand, tuple) and type(operand[0]) is int and operand[0] <= 64:
            width, bits = operand
            return bits - (1 << 64) if width == 64 and bits >> 63 else bits
        if m[1].startswith("ToBV") and type(operand) is int:
            width = int(m[1][4:])
            return (width, operand % (1 << width))
    elif "==" in expr:
        left, right = expr.split("==", 1)
        return ("bool", replay_operand(left, symbols) == replay_operand(right, symbols))
    elif m := re.fullmatch(r"(S\d+) \? (\S+) : (\S+)", expr):
        condition = symbols[m[1]]
        if condition in (("bool", True), ("bool", False)):
            return replay_operand(m[2] if condition[1] else m[3], symbols)
    else:
        return replay_operand(expr, symbols)
    raise ValueError(f"unsupported Herd conversion or choice: {expr}")


def herd_graph(lines, reads, bindings=None, *, concrete=False):
    g = Graph()
    records = [line.split("\t") for line in lines]
    supplied = iter(reads or ())
    symbols = dict(bindings or {})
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
        if width not in (8, 16, 32, 64, 128) or len(addr) != 64:
            raise ValueError(f"invalid raw memory size or address: {record}")
        if d == "R" and reads is not None:
            expected = next(supplied, None)
            if expected is None or not 0 <= expected < (1 << width):
                raise InconsistentCandidate("missing or out-of-range concrete read")
            if concrete:
                if value.startswith("S") or int(value) != expected:
                    raise ValueError(f"expected concrete memory read {expected}, got {value}")
            elif not value.startswith("S") or value in symbols:
                raise ValueError("expected a fresh symbolic read value")
            else:
                symbols[value] = expected
        memory[int(i)] = (d, int(addr, 2), width, value)
    if next(supplied, None) is not None:
        raise InconsistentCandidate("unused concrete read on Herd side")

    # Deliberately small constraint language. Reject unknown constraints,
    # even if their symbols do not occur in a displayed action.
    pending = [line for record in records if record[0] == "constraints"
               for line in json.loads(record[1]).splitlines()]
    while pending:
        deferred = []
        for line in pending:
            m = re.fullmatch(r"(S\d+):=(.+)", line)
            if not m:
                raise ValueError(f"unsupported Herd constraint: {line}")
            try:
                value = replay_expression(m[2], symbols)
            except KeyError:
                deferred.append(line)
                continue
            if m[1] in symbols and symbols[m[1]] != value:
                raise InconsistentCandidate(line)
            symbols[m[1]] = value
        if deferred == pending:
            raise ValueError(f"unresolved Herd constraint: {pending[0]}")
        pending = deferred

    def parse_value(value):
        if value in ("TRUE", "FALSE"):
            return ("bool", value == "TRUE")
        if value.startswith("{"):
            return herd_aggregate(value)
        if value in symbols:
            return symbols[value]
        if re.fullmatch(r"'[01]*'", value):
            return (len(value) - 2, int(value[1:-1] or "0", 2))
        return int(value)

    for fields in records:
        if fields[0] == "constraints":
            continue
        if fields[0] == "memory":
            i = int(fields[1])
            d, addr, width, value = memory[i]
            bits = parse_value(value)
            if type(bits) is not int or not -(1 << (width - 1)) <= bits < (1 << width):
                raise ValueError(f"invalid {width}-bit memory value: {bits}")
            g.add(i, (d, "@memory", 0, addr, (width, bits % (1 << width))))
        elif fields[0] == "node":
            _, i, action = fields
            m = re.fullmatch(r"([RW])0:([\w-]+)\.(\d+)\.([\w-]+)=(.+)", action)
            if m:
                d, fn, scope, name, value = m.groups()
                g.add(int(i), (d, fn, int(scope), name, parse_value(value)))
            elif thrown := re.fullmatch(r"([RW])0:thrown-(\d+)=\{(.*)\}", action):
                g.add(int(i), (thrown[1], "@thrown", int(thrown[2]), "exception",
                               herd_exception_fields(thrown[3])))
            elif shared := re.fullmatch(r"([RW])0:(\w+(?:\.\w+)?)=(.+)", action):
                g.add(int(i), (shared[1], "@global", 0, shared[2], parse_value(shared[3])))
            elif action.startswith("Branching("):
                g.add(int(i), ("branch", "", 0, "Branching", None))
            else:
                raise ValueError(f"unsupported Herd action: {action}")
        elif fields[0] == "addr-port":
            g.address_ports.add(int(fields[1]))
        elif fields[0] == "edge":
            _, a, r, b = fields
            g.edges.add((int(a), r, int(b)))
        else:
            raise ValueError(f"unsupported candidate record: {fields}")
    g.validate()
    return g


def lisp_string(path):
    return '"' + str(path).replace('\\', '\\\\').replace('"', '\\"') + '"'


def acl_result(args, source, tmp, reads, oracle=None):
    ast = tmp / "ast.lsp"
    command = [args.aslref, "--print-lisp", "--no-exec",
               str(HERE / "memory-primitives.asl"), str(source)]
    flags_path = source.with_suffix(".aslref-args.json")
    if flags_path.exists():
        flags = json.loads(flags_path.read_text())
        if not isinstance(flags, list) or not all(isinstance(flag, str) for flag in flags):
            raise ValueError(f"{flags_path}: expected a JSON array of command line arguments")
        command[-1:-1] = flags
    if args.no_primitives:
        command.insert(1, "--no-primitives")
    if args.keep_output:
        execute(command, output=ast)
    else:
        ast.write_text(execute(command))
    # In list replay mode each memory read and each ASL oracle draw shares
    # one cursor. A sentinel distinguishes exhaustion from a valid zero.
    if oracle is None:
        oracle = reads
    if not isinstance(oracle, list) or any(type(v) is not int for v in oracle):
        raise ValueError("oracle replay requires a list of integers")
    words = " ".join(map(str, oracle))
    cat_driver = cat_call = ""
    if args.architectural:
        cat_driver = f'(ld {lisp_string(HERE / "cat-driver.lsp")} :ld-error-action :error)'
        cat_call = "(- (or (eval_result-case res :ev_error) (unit-cat context)))"
    script = f'''
(include-book "portcullis")
(in-package "ASL")
(ld {lisp_string(HERE / "driver.lsp")} :ld-error-action :error)
{cat_driver}
(read-ast-file-into-globals {lisp_string(ast)})
(set-inhibit-output-lst (quote (warning)))
(acl2::set-fmt-hard-right-margin 1000 state)
(acl2::set-fmt-soft-right-margin 1000 state)
(b* ((orac (acl2::update-oracle-mode 3 orac))
     (orac (acl2::update-oracle-st (quote ({words} :replay-end)) orac))
     (- (cw "~%UNIT-BEGIN~%"))
     ((mv res orac ?context) (unit-run (@ :static-env) (@ :ast) orac))
     (- (or (equal (acl2::oracle-st orac) '(:replay-end))
            (cw "ORACLE-LENGTH-MISMATCH~%")))
     {cat_call}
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
    if "ORACLE-LENGTH-MISMATCH" in chunk[1]:
        raise ValueError("ASL execution consumed a different number of oracle words")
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
        if kind == "aggregate" and len(values) == 1:
            typed = acl_component(json.loads(values[0]))
        elif kind == "bool" and values in (["TRUE"], ["FALSE"]):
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
        elif fields[0] in ("ASL-RECORD", "ASL-EXCEPTION"):
            synthetic = fields[0] == "ASL-EXCEPTION"
            if synthetic:
                _, i, d, scope = fields
                fn, name = "@thrown", "exception"
            else:
                _, i, d, fn, scope, name = fields
            items = []
            for item in lines:
                if item == "END-RECORD":
                    break
                items.append(item)
            else:
                raise ValueError("unterminated ACL2 record")
            payload = acl_record_fields(items)
            g.add(int(i), (d, fn, int(scope), name, payload if synthetic else ("record", payload)))
        elif fields[0] == "ASL-TUPLE":
            _, i, d, fn, scope, name, value = fields
            g.add(int(i), (d, fn, int(scope), name, tuple_value(value)))
        elif fields[0] == "ASL-BITS":
            _, i, d, fn, scope, name, width, value = fields
            g.add(int(i), (d, fn, int(scope), name, (int(width), int(value))))
        elif fields[0] == "ASL-BRANCH":
            g.add(int(fields[1]), ("branch", "", 0, "Branching", None))
        elif fields[0] == "ASL-MEMORY":
            _, i, d, addr, width, value = fields
            g.add(int(i), (d, "@memory", 0, int(addr), (int(width), int(value))))
        elif fields[0] == "ASL-ADDR-PORT":
            g.address_ports.add(int(fields[1]))
        elif fields[0] == "ASL-EDGE":
            _, a, r, b = fields
            g.edges.add((int(a), {":ASLDATA": "data", ":ASLPO": "po", ":ASLCTRL": "ctrl"}[r], int(b)))
        else:
            raise ValueError(f"unexpected ACL2 record: {line}")
    g.validate()
    # Check ACL2 before projection, even when Herd has the same spurious edge.
    for a, relation, b in g.edges:
        if relation != "po" and g.nodes[a][0] == "W":
            raise ValueError(f"ACL2 write sources {a} -{relation}-> {b}")
        direction, function = g.nodes[b][:2]
        if relation == "data" and direction == "R" and function != "@memory":
            raise ValueError(f"ACL2 data edge into fixed read {a} -> {b}")
    return g


CAT_SETS = {"AArch64", "AArch64_Finals", "AArch64_ADDR", "AArch64_DATA", "AArch64_BCC"}
CAT_RELS = {"aarch64_iico_data", "aarch64_iico_ctrl", "aarch64_iico_order"}
CAT_OUTPUTS = {("SET", name) for name in CAT_SETS} | {("REL", name) for name in CAT_RELS}


def split_cat(records):
    start = next((i for i, line in enumerate(records) if line.startswith("CAT ")), None)
    if start is None or records[start] not in ("CAT allowed", "CAT forbidden"):
        raise ValueError(f"missing or failed CAT evaluation: {records[start:] if start is not None else ''}")
    if records[start] == "CAT forbidden":
        return records[:start], None
    bindings = {}
    for line in records[start+1:]:
        kind, name, *fields = line.split()
        if name in bindings or (kind, name) not in CAT_OUTPUTS:
            raise ValueError(f"unexpected CAT output: {line}")
        ids = list(map(int, fields))
        if kind == "REL" and len(ids) % 2:
            raise ValueError(f"incomplete relation: {line}")
        bindings[name] = set(ids) if kind == "SET" else set(zip(ids[::2], ids[1::2]))
    missing = (CAT_SETS | CAT_RELS) - bindings.keys()
    if missing:
        raise ValueError(f"missing CAT bindings: {sorted(missing)}")
    return records[:start], bindings


def projection(raw, bindings):
    # Relations can mention branches removed by the final redefinition of
    # AArch64. Include every referenced event and mark membership separately.
    edges = {(a, name, b) for name in CAT_RELS for a, b in bindings[name]}
    ids = set().union(*(bindings[name] for name in CAT_SETS))
    ids.update(i for a, _, b in edges for i in (a, b))
    graph = Graph(edges=edges)
    for i in ids:
        if i not in raw.nodes:
            raise ValueError(f"unknown event {i} in CAT output")
        node = raw.nodes[i]
        if node[1] == "@global":
            # ASLSem converts architectural bitvectors to unsigned integers
            # and prints architecture names for runtime register accesses.
            name = {"SP": "_SP_EL0", "PC": "_PC", "Res": "RESADDR"}.get(node[3], node[3])
            value = node[4]
            if isinstance(value, tuple) and type(value[0]) is int:
                width, bits = value
                if width != 64:
                    raise ValueError(f"unexpected register width for {name}: {width}")
                value = bits
            node = (*node[:3], name, value)
        memberships = tuple(sorted(name for name in CAT_SETS if i in bindings[name]))
        graph.add(i, (*node, memberships))
    return graph


def compare_results(acl, herd, reads, body, bindings=None, *, concrete=False, architectural=False):
    a_result, a_records = acl
    h_result, h_records = herd
    if a_result != h_result:
        return f"outcome ACL2 {a_result}; Herd {h_result}"
    if a_result.kind == "error":
        return None
    if architectural:
        a_records, left = split_cat(a_records)
        h_records, right = split_cat(h_records)
    a = acl_graph(a_records)
    # Concrete aslgraph already checks consumption at execution time.
    # A discard may consume a value yet drop the load from the graph.
    # Compare the actual projected access labels in that case.
    h = herd_graph(h_records, None if architectural and concrete else reads,
                   bindings, concrete=concrete)
    if architectural:
        if left is None or right is None:
            if left is right:
                return None
            return ("ACL2" if left is None else "Herd") + " alone rejected the graph at asl_determinism"
        return compare(projection(a, left), projection(h, right), architectural=True)
    return compare(a.body(), h.body()) if body and a_result.kind == "normal" else compare(a, h)


def run_case(index, source, args, root):
    try:
        if args.keep_output:
            directory = root / f"{index:03d}-{source.stem}"
            directory.mkdir()
            workdir = nullcontext(directory)
        else:
            workdir = tempfile.TemporaryDirectory()
        with workdir as tmp:
            reads = memory_reads(source)
            path = source.with_suffix(".replay.json")
            replay = json.loads(path.read_text()) if path.exists() else {}
            if not isinstance(replay, dict) or replay.keys() - {"oracle", "symbols", "arbitrary"}:
                raise ValueError("expected a replay object with oracle, symbols or arbitrary fields")
            concrete = args.herd_mode != "symbolic"
            unified = args.herd_mode == "acl2-oracle"
            arbitrary = replay.get("arbitrary", [])
            if not isinstance(arbitrary, list) or any(type(v) not in (str, int, bool) for v in arbitrary):
                raise ValueError("expected a list of scalar Herd arbitrary values")
            bindings = replay.get("symbols", {})
            if not isinstance(bindings, dict) or any(not re.fullmatch(r"S\d+", k) or type(v) is not int
                                                     for k, v in bindings.items()):
                raise ValueError("expected integer symbol bindings")
            a = acl_result(args, source.resolve(), Path(tmp), reads, replay.get("oracle"))
            h = herd_result(args.aslgraph, source.resolve(),
                           Path(tmp) / "herd.tsv" if args.keep_output else None,
                           architectural=args.architectural, concrete=concrete, reads=reads, arbitrary=arbitrary,
                           oracle=replay.get("oracle", reads) if unified else None)
        differences = []
        for candidate in h:
            try:
                diff = compare_results(a, candidate, None if unified else reads, args.body, None if concrete else bindings,
                                       concrete=concrete, architectural=args.architectural)
            except InconsistentCandidate:
                continue
            if diff is None:
                break
            differences.append(diff)
        else:
            diff = differences[0] if differences else "no candidate satisfies the concrete replay"
        status = "DIFF" if diff else "PASS"
        if not diff and a[0].kind == "error":
            diff = f"matching {a[0].kind} {a[0].detail} (outcome only)"
    except (ValueError, OSError, KeyError, subprocess.TimeoutExpired) as error:
        status, diff = "ERROR", str(error)
    return status, f"{status} {source.name}" + (f"  {diff}" if diff else "")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("files", nargs="*", type=Path)
    modes = p.add_mutually_exclusive_group()
    modes.add_argument("--architectural", action="store_true", help="compare all eight asl.cat outputs")
    modes.add_argument("--body", action="store_true", help="compare the induced graph without main's return slot")
    p.add_argument("--keep-output", action="store_true",
                   help="retain per-case files in a new directory under the current directory")
    p.add_argument("--acl2", default=os.getenv("ACL2", str(ROOT.parent / "acl2/saved_acl2")))
    p.add_argument("--no-primitives", action="store_true",
                   help="ask ASLRef to export standard library bodies for ACL2")
    p.add_argument("--aslref", default=str(ROOT / "_build/default/asllib/aslref.exe"))
    p.add_argument("--herd-mode", choices=("concrete", "symbolic", "acl2-oracle"), default="concrete",
                   help="Herd execution mode (default: %(default)s)")
    p.add_argument("--aslgraph", default=str(ROOT / "_build/default/herd/aslgraph.exe"))
    p.add_argument("-j", "--jobs", type=int, default=min(4, os.cpu_count() or 1),
                   help="maximum number of fixtures to run concurrently (default: %(default)s)")
    args = p.parse_args()
    if args.jobs < 1:
        p.error("--jobs must be at least 1")
    failures = 0
    sources = args.files or sorted((HERE / "cases").glob("*.asl"))
    if args.architectural and not args.files:
        sources = [f for f in sources if re.search(r"\b(?:read_memory|write_memory|_PC|_SP_EL0|RESADDR)\b", f.read_text())]
        sources += sorted((HERE / "architectural").glob("*.asl"))
    root = None
    if args.keep_output:
        root = Path(tempfile.mkdtemp(prefix="asl-test-output-", dir=Path.cwd()))
        print(f"Output directory: {root}", flush=True)
    pool = ThreadPoolExecutor(max_workers=args.jobs)
    try:
        pending = [pool.submit(run_case, index, source, args, root)
                   for index, source in enumerate(sources, 1)]
        for future in pending:
            status, line = future.result()
            print(line, flush=True)
            failures += status != "PASS"
    finally:
        pool.shutdown(wait=True, cancel_futures=True)
    print(f"Failures: {failures}")
    return int(bool(failures))


if __name__ == "__main__":
    raise SystemExit(main())
