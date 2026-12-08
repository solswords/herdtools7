"""Regression checks for the comparison itself."""
import unittest

from run import Graph, compare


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


if __name__ == "__main__":
    unittest.main()
