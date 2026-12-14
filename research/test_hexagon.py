import unittest

import hexagon as hx
from verify_hexagon import examine, query_check


def example(d):
    """The hub family from unbounded.md, with shifted integer edge weights."""
    edges = []
    for i in range(d):
        edges += [(*sorted((i, (i+1) % d)), d-1-i), (i, d+i, 0),
                  (d+i, 2*d, i), (d+i, 2*d+1, 0)]
    return edges


class HexagonTests(unittest.TestCase):
    def test_degenerate(self):
        self.assertEqual(hx.solve(0, [], 0, 1, 3), frozenset())
        self.assertIsNone(hx.solve(0, [], -1, 1, 3))
        self.assertIsNone(hx.solve(3, [(0, 1, 0)], 0, 1, 3))
        self.assertIsNone(hx.solve(4, [(1, 0, 1)], 1, 1, 3))

    def test_exceptional_parameters(self):
        with self.assertRaises(ValueError):
            hx.solve(2, [(1, 0, 1)], 1, 2, 4)
        with self.assertRaises(ValueError):
            hx.coordinates(frozenset({(0, 1, 0)}), frozenset({(0, 1, 2)}), 1, 3)

    def test_parallel_and_negative(self):
        edges = [(0, 1, -9), (1, 0, -9), (0, 1, -7), (0, 1, -4)]
        for z in range(-10, 0):
            answer = hx.solve(2, edges, z, 2, 3)
            if z in (-9, -7, -4):
                self.assertEqual(answer, {(0, 1, z)})
            else:
                self.assertIsNone(answer)

    def test_hubs(self):
        for d in range(4, 11):
            self.assertTrue(examine(2*d+2, example(d), 1, d-1, True))

    def test_need_both_sides(self):
        # Rectangle 0..3 squared. For weight 3 the two alternatives are
        # (0,1) or (3,0). Only the second is available in this graph.
        edges = [(i, i+1, z) for i in (0, 2, 4) for z in (0, 1, 4)]
        self.assertEqual(hx.strip_queries(3, 3, 3, 1, 3), [(0, 1, -1), (3, 0, 3)])
        self.assertTrue(examine(6, edges, 1, 3, True))

    def test_upper_lower(self):
        # Mirroring weights exchanges the use of low and high matchings.
        for a, b in [(1, 5), (4, 10)]:
            for extra in (a, b):
                for mid in (a, b):
                    for s in (1, -1):
                        edges = [(0, 1, s*z) for z in (0, extra)]
                        edges += [(2, 3, s*z) for z in (0, mid, a+b)]
                        self.assertTrue(examine(4, edges, a, b, True))

    def test_bit_lengths(self):
        a = 2**90+1
        b = 2**120
        edges = [(0, 1, z) for z in (0, a, a+b)]
        self.assertEqual(hx.solve(2, edges, a, a, b), {(0, 1, a)})
        self.assertIsNone(hx.solve(2, edges, b, a, b))

    def test_queries(self):
        self.assertGreater(query_check(4), 1000)


if __name__ == "__main__":
    unittest.main()
