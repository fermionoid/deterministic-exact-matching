"""Regression tests for the count reduction, including two interior gaps."""

import unittest
from fractions import Fraction
from itertools import combinations, product
from math import lcm
from random import Random

import block_counts as bc
import endpoints
import split_counts
from channels import instance
from rings import Rings
from stretch import square, stretch


def parity_trap():
    """Two red bicliques. Short horizontal blue edges can only use pairs."""
    edges = []
    for offset, size, pairs in ((0, 6, 1), (12, 5, 2)):
        edges.extend([offset + i, offset + size + j, 1] for i, j in product(range(size), repeat=2))
        for start in (offset, offset + size):
            edges.extend([start + 2 * j, start + 2 * j + 1, 0] for j in range(pairs))
    return {"n": 22, "r": 5, "edges": edges}


class TestCounts(unittest.TestCase):
    def check(self, case, expected, **kwargs):
        result = bc.solve(case, **kwargs)
        self.assertIs(result["yes"], expected)
        if expected:
            indices = result["witness"]
            self.assertTrue(all(0 <= j < len(case["edges"]) for j in indices))
            edges = [case["edges"][i] for i in indices]
            self.assertEqual(sorted(v for e in edges for v in e[:2]), list(range(case["n"])))
            self.assertEqual(sum(e[2] for e in edges), case["r"])
        else:
            self.assertIsNone(result["witness"])
        return result

    def test_both_ends_of_a_hole(self):
        for variant in ("complete", "holes"):
            case = instance(6, variant)
            for target, expected in [(23, True), (24, True), (25, False)]:
                case["r"] = target
                result = self.check(case, expected, line_only=True)
                self.assertEqual((result["blocks"], result["dimension"]), (7, 1))
                self.assertEqual(result["matching_calls"], 1)
        case = Rings(2).instance()
        for target in (130, 131, 132):
            case["r"] = target
            result = self.check(case, target != 131, line_only=True)
            self.assertEqual((result["blocks"], result["dimension"]), (23, 1))
            self.assertEqual(result["matching_calls"], int(target != 131))

    def test_why_parity_matters(self):
        case = parity_trap()
        n, k, (blue, red) = bc._parse(case)
        blocks = bc.rectangles(red)
        values = [bc._probe(n, blue, red, blocks, (i, k - i))[0] for i in range(k + 1)]
        self.assertEqual(values, [8, 8, 4, 4, 0, 4])
        # The adjacent equal values at 2 and 3 break unsplit bisection.
        self.assertGreater(values[bc._minimum(range(6), values.__getitem__)], 0)
        for target in range(12):
            case["r"] = target
            self.check(case, target in {5, 7, 9, 11}, line_only=True)

    def test_degenerate_and_parallel(self):
        self.check({"n": 0, "edges": [], "r": 0}, True)
        for n, k in [(0, 1), (2, -1), (3, 0), (4, 0)]:
            self.check({"n": n, "edges": [], "r": k}, False)
        case = {"n": 2, "r": 1, "edges": [[1, 0, 1], [0, 1, 0], [0, 1, 1]]}
        self.check(case, True, blocks=[([0], [1]), ([1], [0])])
        case["r"] = 0
        self.check(case, True)

    def test_covers(self):
        case = {"n": 4, "r": 2, "edges": [[0, 1, 1], [2, 3, 1]]}
        for invalid in [[], [([0], [1])], [([0, 2], [1, 3])], [([0], [0])]]:
            with self.assertRaises(ValueError):
                bc.solve(case, blocks=invalid)
        with self.assertRaises(ValueError):
            bc.solve({"n": 1, "edges": [[0, 0, 0]], "r": 0})

    def test_dimension_guard(self):
        hub = self.check(instance(6, "hub"), None, line_only=True)
        self.assertEqual(hub["dimension"], 11)
        self.assertEqual(hub["matching_calls"], 0)
        self.check(instance(2, "hub"), True)
        self.check(stretch(square(), 4), False, line_only=True)

    def test_endpoint_counts(self):
        for n in (8, 12, 20):
            rest = [v for v in range(n) if v not in (1, 3)]
            edges = [[0, 1, 0], [2, 3, 0], [1, 3, 1]]
            edges += [[u, v, 1] for u, v in combinations(rest, 2)]
            for miss in range(3):
                case = {"n": n, "r": n // 2 - miss, "edges": edges}
                self.assertEqual(self.check(case, None, line_only=True)["dimension"], n - 5)
                result = endpoints.solve(case)
                self.assertEqual(result["dimension"], 0)
                self.assertEqual(result["matching_calls"], int(miss != 1))
                self.assertIs(result["yes"], miss != 1)
                if result["yes"]:
                    out = [edges[j] for j in result["witness"]]
                    self.assertEqual(sorted(x for e in out for x in e[:2]), list(range(n)))
                    self.assertEqual(sum(e[2] for e in out), case["r"])

    def test_shared_vertices_gap(self):
        m, n = 10, 36
        layers = [
            ([0, 1, *range(4, 2 * m, 2)], [2, 3, *range(5, 2 * m, 2)]),
            ([0, 2, *range(2 * m, n, 2)], [1, 3, *range(2 * m + 1, n, 2)]),
        ]
        for bit in (0, 1):
            edges = [
                [u, v, 1 ^ c ^ bit]
                for c, (a, b) in enumerate(layers)
                for i, u in enumerate(a)
                for j, v in enumerate(b)
                if i != j and i % 2 <= j % 2 and not (c and (u, v) == (0, 3))
            ]
            self.assertEqual(len(edges), 129)
            for k in (8, 9, 10):
                case = {"n": n, "r": k, "edges": edges}
                self.assertIsNone(split_counts.solve(case)["yes"])
                self.assertEqual(self.check(case, None, line_only=True)["dimension"], 14 - bit)
                result = endpoints.solve(case)
                self.assertEqual(result["dimension"], 1)
                self.assertEqual(result["matching_calls"], 1 + int(k == 9))
                self.assertIs(result["yes"], k != 9)
                if k != 9:
                    out = [edges[j] for j in result["witness"]]
                    self.assertEqual(sorted(x for e in out for x in e[:2]), list(range(n)))
                    self.assertEqual(sum(e[2] for e in out), k)

    def test_three_connected_limit(self):
        for size in (3, 4, 5):
            edges = [[i, size + j, int(i == j)] for i, j in product(range(size), repeat=2)]
            case = {"n": 2 * size, "edges": edges, "r": size - 1}
            result = self.check(case, None, line_only=True)
            self.assertEqual(result["dimension"], size - 1)
            self.assertIsNone(endpoints.solve(case)["yes"])
            result = split_counts.solve(case)
            self.assertIsNone(result["yes"])
            self.assertEqual(result["unresolved_queries"], 1)
            self.check(case, False)

    def test_boundary(self):
        for target, expected in [(24, True), (25, False)]:
            case = instance(6, "hub")
            case["r"] = target
            answer = split_counts.solve(case)
            self.assertEqual(answer["boundary"], [48, 97])
            self.assertEqual(answer["max_local_dimension"], 1)
            self.assertEqual(answer["unresolved_queries"], 0)
            self.assertIs(answer["yes"], expected)
            if expected:
                edges = [case["edges"][j] for j in answer["witness"]]
                self.assertEqual(sorted(v for e in edges for v in e[:2]), list(range(98)))
                self.assertEqual(sum(e[2] for e in edges), target)

    def test_boundary_states(self):
        # One part consumes both boundary vertices. A second part cannot reuse them.
        a = {(3, 2): [1, 2]}
        self.assertFalse(split_counts._combine(a, a, 4))
        # A genuine witness supersedes an earlier unresolved decomposition.
        options = split_counts._combine({(0, 0): None, (1, 1): [0]}, {(1, 1): [2], (0, 0): []}, 1)
        self.assertEqual(options[1, 1], [0])
        # An unresolved interior component cannot justify a negative answer.
        case = instance(4, "hub")
        self.assertIsNone(split_counts.solve(case, [])["yes"])
        for boundary in ([], [0, 1], [0, 1, 2, 3]):
            case = square()
            self.assertIs(split_counts.solve(case, boundary)["yes"], False)
            case["r"] = 2
            self.assertIs(split_counts.solve(case, boundary)["yes"], True)

    def test_congruences(self):
        rng = Random(721)
        for _ in range(1000):
            forms = [
                (
                    Fraction(rng.randint(-10, 10), rng.randint(1, 9)),
                    Fraction(rng.randint(-20, 20), rng.randint(1, 9)),
                )
                for _ in range(rng.randint(1, 5))
            ]
            caps = [rng.randint(0, 25) for _ in forms]
            ok = [
                z
                for z in range(41)
                if all(
                    (a * z + b).denominator == 1 and 0 <= a * z + b <= bound
                    for (a, b), bound in zip(forms, caps)
                )
            ]
            self.assertEqual(list(bc._progression(forms, caps, 40)), ok)
        forms = [(Fraction(1, 6), Fraction(0)), (Fraction(1, 8), Fraction(0))]
        self.assertEqual(bc._progression(forms, [100, 100], 100).step, lcm(6, 8))


if __name__ == "__main__":
    unittest.main()
