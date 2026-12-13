"""Check the oracle against independent edge-subset enumeration."""
from itertools import combinations, product
import json
from pathlib import Path
import unittest

from oracle import solve


def brute(n, edges):
    covered = set(range(n))
    results = set()
    for selected in combinations(edges, n // 2):
        if {v for e in selected for v in e[:2]} == covered:
            results.add(sum(e[2] for e in selected))
    return sorted(results)


class OracleTests(unittest.TestCase):
    def check_case(self, case):
        n, edges, r = case["n"], case["edges"], case["r"]
        result = solve(case)
        self.assertEqual(result["attainable"], brute(n, edges))
        self.assertEqual(result["yes"], r in result["attainable"])
        if result["yes"]:
            selected = [edges[i] for i in result["witness"]]
            self.assertEqual(sorted(v for e in selected for v in e[:2]), list(range(n)))
            self.assertEqual(sum(e[2] for e in selected), r)
        else:
            self.assertIsNone(result["witness"])

    def test_exhaustive_four_vertices(self):
        pairs = list(combinations(range(4), 2))
        for colors in product((None, 0, 1), repeat=6):
            edges = [[u, v, c] for (u, v), c in zip(pairs, colors) if c is not None]
            for r in range(3):
                self.check_case({"n": 4, "edges": edges, "r": r})

    def test_fixtures(self):
        for name, expected in {"triangles": [1, 3], "square": [0, 2], "even-gap": [0, 4]}.items():
            file = Path(__file__).with_name("cases") / (name + ".json")
            case = json.loads(file.read_text(encoding="utf-8"))
            self.check_case(case)
            self.assertEqual(solve(case)["attainable"], expected)

    def test_degenerate_and_parallel(self):
        for n, edges in [(0, []), (3, [[1, 2, 1]]), (2, []), (2, [[1, 0, 1], [0, 1, 0]])]:
            for r in (-1, 0, 1, 2, 10**12):
                self.check_case({"n": n, "edges": edges, "r": r})

    def test_bad_input(self):
        for edge in [[0, 0, 1], [0, 2, 1], [0, 1, 2], [0, 1, False], []]:
            with self.assertRaises(ValueError):
                solve({"n": 2, "r": 1, "edges": [edge]})


if __name__ == "__main__":
    unittest.main()
