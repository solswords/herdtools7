"""Regression checks for the comparison itself."""
import unittest

from run import Graph, Outcome, compare, compare_results, herd_exception_fields, parse_herd_result


class ComparisonTests(unittest.TestCase):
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

    def test_missing_repeated_access(self):
        node = ("R", "main", 0, "x", 1)
        self.assertIsNotNone(compare(Graph({1: node, 2: node}), Graph({3: node})))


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
