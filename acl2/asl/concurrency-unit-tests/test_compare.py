"""Regression checks for the comparison itself."""
import unittest

from run import (Graph, Outcome, acl_graph, compare, compare_results, herd_graph, herd_exception_fields,
                 parse_herd_result, projection, split_cat)


class ComparisonTests(unittest.TestCase):
    def test_acl2_dependency_endpoints(self):
        nodes = ["ASL-NODE 0 R main 0 x 1", "ASL-NODE 1 W main 0 y 1",
                 "ASL-NODE 2 R main 0 y 1", "ASL-MEMORY 3 R 1 8 0"]
        for edge in ("1 :ASLCTRL 2", "1 :ASLDATA 3", "0 :ASLDATA 2"):
            with self.subTest(edge=edge), self.assertRaises(ValueError):
                acl_graph(nodes + ["ASL-EDGE " + edge])
        acl_graph(nodes + ["ASL-EDGE 1 :ASLPO 2", "ASL-EDGE 0 :ASLDATA 3",
                           "ASL-EDGE 0 :ASLCTRL 2"])

    def test_address_port_roles(self):
        nodes = {0: ("R", "main", 0, "address", 8), 1: ("R", "main", 0, "payload", 8),
                 2: ("W", "@memory", 0, 8, (8, 8))}
        edges = {(0, "data", 2), (1, "data", 2), (0, "po", 2), (1, "po", 2)}
        acl = Graph(nodes, edges, {0})
        self.assertIsNone(compare(acl, Graph(nodes, edges, {0})))
        self.assertIsNotNone(compare(acl, Graph(nodes, edges, {1})))

    def test_raw_access_contract(self):
        for record in ("memory\t0\t8\tW['0']=1",
                       f"memory\t0\t24\tW['{'0' * 64}']=1",
                       "unsupported-memory-attributes\t0"):
            with self.subTest(record=record), self.assertRaises(ValueError):
                herd_graph([record], [])

    def test_candidate_requires_one_valuation(self):
        records = ['constraints\t"S2:=TRUE\\nS3:=S2 ? 3 : 5\\nS2:=S1==0"',
                   "node\t0\tW0:main.0.result=S3"]
        self.assertEqual(herd_graph(records, [], {"S1": 0}).nodes[0][-1], 3)
        with self.assertRaises(ValueError):
            herd_graph(records, [], {"S1": 1})

    def test_memory_replay_tracks_read_occurrences(self):
        zero, one = "0" * 64, "0" * 63 + "1"
        records = [f"memory\t1\t8\tR['{zero}']=S1", f"memory\t2\t8\tR['{zero}']=S2",
                   'constraints\t"S4:=ToAArch64(S3)\\nS3:=ToBV8(S2)"',
                   f"memory\t3\t8\tW['{one}']=S4"]
        graph = herd_graph(records, [17, 255])
        self.assertEqual([node[-1] for node in graph.nodes.values()],
                         [(8, 17), (8, 255), (8, 255)])
        for bad in ([17], [17, 255, 1], [17, -1], [17, 256]):
            with self.subTest(reads=bad), self.assertRaises(ValueError):
                herd_graph(records, bad)

    def test_memory_replay_rejects_unresolved_conversions(self):
        with self.assertRaisesRegex(ValueError, "unresolved"):
            herd_graph(['constraints\t"S1:=ToBV8(S2)\\nS2:=ToAArch64(S1)"'], [])

    def test_nested_storage_values(self):
        normal = Outcome("normal")
        acl = (normal, ['ASL-TUPLE 1 R main 0 a [{"fields":[["x",[true,{"bits":[2,1]}]]]}]'])
        def check(value):
            return compare_results(acl, (normal, ["node\t0\tR0:main.0.a=" + value]), [], False)
        self.assertIsNone(check("{{x:{TRUE,'01'},}}"))
        self.assertIsNotNone(check("{{x:{TRUE,'1'},}}"))
        self.assertIsNotNone(check("{{y:{TRUE,'01'},}}"))

    def test_collection_field_location(self):
        normal = Outcome("normal")
        acl = (normal, ["ASL-BITS 1 W @global 0 bank.low 0 0"])
        def check(name):
            return compare_results(acl, (normal, [f"node\t0\tW0:{name}=''"]), [], False)
        self.assertIsNone(check("bank.low"))
        self.assertIsNotNone(check("bank.high"))
        self.assertIsNotNone(check("bank"))

    def test_scope_and_event_renaming(self):
        left = Graph({1: ("R", "f", 6, "x", 3), 2: ("R", "f", 9, "x", 3)},
                     {(1, "po", 2)})
        right = Graph({8: ("R", "f", 0, "x", 3), 7: ("R", "f", 1, "x", 3)},
                      {(7, "po", 8)})
        self.assertIsNone(compare(left, right))
        right.nodes[7] = right.nodes[8]
        self.assertIsNotNone(compare(left, right))

    def test_order_closure_and_extra_dependency(self):
        nodes = {i: ("W", "main", 0, "x", i) for i in range(3)}
        left = Graph(nodes, {(0, "po", 1), (1, "data", 2)})
        right = Graph(nodes, {(0, "po", 1), (1, "po", 2), (0, "po", 2), (1, "data", 2)})
        self.assertIsNone(compare(left, right))
        right.edges.add((0, "data", 2))
        self.assertIsNotNone(compare(left, right))

    def test_equal_values_keep_positional_dependencies(self):
        # Both candidate graphs have the same events and ordering. Only the
        # correspondence between actual reads and formal writes changes.
        nodes = {0: ("R", "main", 0, "left", 7), 1: ("R", "main", 0, "right", 7),
                 2: ("W", "f", 1, "x", 7), 3: ("W", "f", 1, "y", 7)}
        order = {(i, "po", j) for i in (0, 1) for j in (2, 3)}
        expected = Graph(nodes, order | {(0, "data", 2), (1, "data", 3)})
        crossed = Graph(nodes, order | {(0, "data", 3), (1, "data", 2)})
        self.assertIsNotNone(compare(crossed, expected))

    def test_tuple_valued_slot_preserves_shape_and_order(self):
        normal = Outcome("normal")
        acl = (normal, ["ASL-TUPLE 3 W f 1 return-0 [2,[-1,3]]"])
        def herd(value):
            return (normal, ["node\t8\tW0:f.0.return-0=" + value])
        self.assertIsNone(compare_results(acl, herd("{2,{-1,3}}"), [], False))
        for different in ("{2,-1,3}", "{{-1,3},2}"):
            self.assertIsNotNone(compare_results(acl, herd(different), [], False))
        bits = (normal, ["ASL-BITS 3 W f 1 return-0 2 1"])
        self.assertIsNotNone(compare_results(bits, herd("{2,1}"), [], False))

    def test_tuple_components_preserve_bit_width_and_type(self):
        normal = Outcome("normal")
        acl = (normal, ['ASL-TUPLE 1 W f 0 saved [true,1,{"bits":[3,1]}]'])
        def candidate(value):
            return (normal, ["node\t1\tW0:f.0.saved=" + value])
        self.assertIsNone(compare_results(acl, candidate("{TRUE,1,'001'}"), [], False))
        for value in ("{1,1,'001'}", "{TRUE,1,'1'}", "{TRUE,1,1}"):
            self.assertIsNotNone(compare_results(acl, candidate(value), [], False))

    def test_boolean_access_values(self):
        normal = Outcome("normal")
        for value, other, integer in (("TRUE", "FALSE", "1"), ("FALSE", "TRUE", "0")):
            acl = (normal, [f"ASL-BOOL 1 R probe 0 flag {value}"])
            for candidate in (value, other, integer):
                herd = (normal, [f"node\t4\tR0:probe.2.flag={candidate}"])
                self.assertEqual(compare_results(acl, herd, [], False) is None,
                                 candidate == value)

    def test_named_exception_event(self):
        normal = Outcome("normal")
        acl = (normal, ["ASL-RECORD 1 R main 0 pending", "FIELD code int -3",
                        "FIELD mask bits 3 1", "END-RECORD"])
        def candidate(mask):
            return (normal, [f"node\t4\tR0:main.2.pending={{mask:{mask},code:-3,}}"])
        self.assertIsNone(compare_results(acl, candidate("'001'"), [], False))
        self.assertIsNotNone(compare_results(acl, candidate("'1'"), [], False))
        with self.assertRaises(ValueError):
            compare_results((normal, acl[1][:-1]), candidate("'001'"), [], False)

    def test_synthetic_exception_access_records(self):
        normal = Outcome("normal")
        acl = (normal, ["ASL-EXCEPTION 0 W 0", "END-RECORD",
                        "ASL-EXCEPTION 1 R 0", "END-RECORD", "ASL-EDGE 0 :ASLPO 1"])
        def candidate(slot):
            return (normal, ["node\t3\tW0:thrown-1={}", f"node\t4\tR0:thrown-{slot}={{}}",
                             "edge\t3\tpo\t4"])
        self.assertIsNone(compare_results(acl, candidate(1), [], False))
        self.assertIsNotNone(compare_results(acl, candidate(2), [], False))

    def test_equal_exceptions_keep_their_storage_identity(self):
        def access(direction, slot):
            return (direction, "@thrown", slot, "exception", (("payload", ("int", 7)),))
        nodes = {0: access("W", 1), 1: access("R", 1),
                 2: access("W", 2), 3: access("R", 2)}
        order = {(0, "po", 1), (1, "po", 2), (2, "po", 3)}
        expected = Graph(nodes, order)
        renamed = {i: access(n[0], n[2] + 5) for i, n in nodes.items()}
        self.assertIsNone(compare(Graph(renamed, order), expected))
        renamed[3] = access("R", 6)
        self.assertIsNotNone(compare(Graph(renamed, order), expected))

    def test_missing_repeated_access(self):
        node = ("R", "main", 0, "x", 1)
        self.assertIsNotNone(compare(Graph({1: node, 2: node}), Graph({3: node})))


class ArchitecturalTests(unittest.TestCase):
    def bindings(self):
        _, outputs = split_cat([
            "CAT allowed", "SET AArch64 1 2", "SET AArch64_Finals",
            "SET AArch64_ADDR 1", "SET AArch64_DATA 2", "SET AArch64_BCC",
            "REL aarch64_iico_data 1 3", "REL aarch64_iico_ctrl 3 2",
            "REL aarch64_iico_order"])
        return outputs

    def test_common_mapping_includes_hidden_branch(self):
        read = ("R", "@global", 0, "SP", 8)
        raw = Graph({1: read, 2: read, 3: ("branch", "", 0, "Branching", None)})
        left = projection(raw, self.bindings())
        self.assertIn(3, left.nodes)
        swapped = self.bindings()
        swapped["AArch64_ADDR"], swapped["AArch64_DATA"] = {2}, {1}
        self.assertIsNotNone(compare(left, projection(raw, swapped), architectural=True))
        swapped["aarch64_iico_data"] = {(2, 3)}
        swapped["aarch64_iico_ctrl"] = {(3, 1)}
        self.assertIsNone(compare(left, projection(raw, swapped), architectural=True))

    def test_direct_relations_and_membership(self):
        raw = Graph({i: ("R", "@global", 0, "PC", i) for i in (1, 2, 3)})
        left = projection(raw, self.bindings())
        for name in self.bindings():
            changed = self.bindings()
            changed[name] ^= {(1, 2)} if name.startswith("aarch64_") else {3}
            self.assertIsNotNone(compare(left, projection(raw, changed), architectural=True), name)

    def test_incomplete_output_and_rejection(self):
        with self.assertRaises(ValueError):
            split_cat(["CAT allowed", "SET AArch64"])
        with self.assertRaises(ValueError):
            split_cat(["CAT unsolved"])
        rejected = (Outcome("normal"), ["CAT forbidden"])
        self.assertIsNone(compare_results(rejected, rejected, [], False, architectural=True))


class OutcomeTests(unittest.TestCase):
    def test_dynamic_error_codes(self):
        error = (Outcome("error", "DE_DAF"), [])
        self.assertIsNone(compare_results(error, error, [], False))
        self.assertIsNotNone(compare_results(error, (Outcome("error", "DE_LE"), []), [], False))
        self.assertIsNotNone(compare_results(error, (Outcome("normal"), []), [], False))

    def test_thrown_type_and_typed_fields(self):
        fields = herd_exception_fields("b:TRUE,a:1,")
        thrown = (Outcome("throw", "Signal", fields), [])
        same = Outcome("throw", "Signal", herd_exception_fields("a:1,b:TRUE,"))
        self.assertIsNone(compare_results(thrown, (same, []), [], True))
        for other in (Outcome("throw", "Other", fields),
                      Outcome("throw", "Signal", herd_exception_fields("a:'1',b:TRUE,")),
                      Outcome("throw", "Signal", herd_exception_fields("a:2,b:TRUE,")),
                      Outcome("error", "DE_UE")):
            self.assertIsNotNone(compare_results(thrown, (other, []), [], True))

    def test_matching_throw_requires_matching_graph(self):
        outcome = Outcome("throw", "Signal")
        acl = (outcome, ["ASL-NODE 1 R main 0 x 7", "ASL-NODE 2 W main 0 y 7",
                         "ASL-EDGE 1 :ASLDATA 2"])
        records = ["node\t8\tR0:main.1.x=7", "node\t9\tW0:main.1.y=7",
                   "edge\t8\tpo\t9", "edge\t8\tdata\t9"]
        def candidate(graph):
            return parse_herd_result(["candidate\t0", "outcome\tthrow\tSignal {}",
                                      *graph, "end"])
        self.assertIsNone(compare_results(acl, candidate(records), [], False))
        for body in (True, False):
            self.assertIsNotNone(compare_results(acl, candidate(records[:-1]), [], body))
            self.assertIsNotNone(compare_results(acl, candidate([]), [], body))

    def test_graphless_herd_throw_rejected(self):
        with self.assertRaises(ValueError):
            parse_herd_result(["outcome\tthrow\tSignal {}"])

    def test_unsupported_payload(self):
        with self.assertRaises(ValueError):
            herd_exception_fields("a:S0,")


if __name__ == "__main__":
    unittest.main()
