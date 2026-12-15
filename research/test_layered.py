from collections import Counter
from fractions import Fraction
from itertools import product
from unittest import TestCase
from unittest.mock import patch

from layered import Step, contract, layered_flow, pieces, screen, split, threshold
from reroute import average_conflicts, bad_pair, join, linkage, select
from spread import screen as spread_screen


def loop_corridors(n):
    # A separate optional start and finish per vertex. The only positive
    # arcs are loops. Every positive-cost walk repeats an original vertex.
    return ([(i, i, 0) for i in range(n)] + [(n+i, i, 0) for i in range(n)]
            + [(i, n+i, 0) for i in range(n)] + [(i, i, 1) for i in range(n)])


class RerouteTests(TestCase):
    def test_boundary(self):
        self.assertEqual(join(0, [], []), ((), ()))
        self.assertEqual(join(0, [], [[()]]), ((0,), ()))
        self.assertIsNone(join(1, [], [[((0,),)]]*2))
        with self.assertRaises(ValueError):
            select(2, [], [[]])
        with self.assertRaises(ValueError):
            select(2, [(0, 1)], [[((0, 1), (1,))]])
        with self.assertRaises(ValueError):
            select(2, [], [[((0, 1),)]])

    def test_conditional_choice(self):
        g = [[((0,),), ((1,),), ((1,),)], [((0,),)]]
        self.assertEqual(average_conflicts(2, [], g), Fraction(1, 3))
        self.assertEqual(select(2, [], g), (1, 0))
        self.assertEqual(average_conflicts(2, [], g[::-1]), Fraction(1, 3))
        self.assertEqual(select(2, [], g[::-1]), (0, 1))

    def test_corner(self):
        a = [(i, i+1) for i in range(9) if i % 3 < 2]
        a += [(i, i+3) for i in range(6)]
        p, q = (3, 4, 5), (1, 4, 7)
        self.assertFalse(bad_pair(9, a, p, q, 2))
        self.assertFalse(bad_pair(9, a, q, p, 2))
        indices, paths = join(9, a, [[(p,)], [(q,)]])
        self.assertEqual(indices, (0, 0))
        self.assertEqual(set((path[0], path[-1]) for path in paths), {(3, 7), (1, 5)})
        self.assertTrue(bad_pair(9, a, p, q, 3))

    def test_repeated_endpoint(self):
        self.assertEqual(len(linkage(3, [(0, 1), (0, 2)], [0, 0], [1, 2])), 1)
        self.assertEqual(len(linkage(2, [], [0, 1], [0, 1])), 2)

    def test_spread_without_tuple_search(self):
        # Test the new polynomial selector independently of the first 64 tries.
        n = 24
        edges = [(i, i, w) for i in range(n) for w in (0, 1)]
        with patch("spread._choices", return_value=iter(())), patch(
                "spread.select", wraps=select) as call:
            ans = spread_screen(n, edges, 4)
        self.assertTrue(call.called)
        self.assertEqual(ans.status, "yes")
        self.assertEqual(sum(w for _, _, w in ans.witness), 4)


class LayeredTests(TestCase):
    def test_cost_and_sizes(self):
        self.assertEqual(threshold(0), 1)
        self.assertEqual(screen(0, 0, 1, [], 5).status, "cut")
        self.assertEqual(screen(0, 1, 1, [(0, 0, 0)], 0).witness, (0,))
        self.assertEqual(screen(0, 1, 1, [(0, 0, 7)], 7).witness, (0,))
        with self.assertRaises(ValueError):
            screen(1, 2, 2, [(0, 0, 1)], 1)
        with self.assertRaises(ValueError):
            screen(1, 1, 1, [(0, 0, -1)], 1)
        with self.assertRaises(ValueError):
            threshold(-1)

    def test_empty_cut_with_solution(self):
        # One free path of cost zero, one disjoint positive cycle.
        e = [(0, 0, 0), (1, 1, 0), (0, 0, 1)]
        a = screen(1, 1, 1, e, 1)
        self.assertEqual((a.status, a.flow, a.cut), ("cut", 0, ()))
        self.assertEqual(sum(e[i][2] for i in [1, 2]), 1)

    def test_stack(self):
        vertices = [5, 0, 1, 2, 3, 1, 0, 4, 4, 6]
        costs = [0, 1, 0, 0, 0, 1, 0, 2, 1]
        walk = [Step(u, v, costs[i], i) for i, (u, v) in
                enumerate(zip(vertices, vertices[1:]))]
        parts = split(walk)
        self.assertEqual([[e.index for e in part] for part in parts], [[0, 6, 8], [1, 5], [7]])
        self.assertEqual(pieces(parts[0]), ((8,), ((5, 0, 4), (6,))))
        self.assertEqual(pieces(parts[1]), ((1, 5), ((1,), (0,))))
        self.assertEqual(pieces(parts[2]), ((7,), ((4,),)))

    def test_repeats_come_apart(self):
        for n, d in product(range(1, 8), range(1, 5)):
            e = loop_corridors(n)
            a = screen(n, n, n, e, d)
            self.assertEqual(a.flow, n)
            self.assertEqual(a.status, "yes" if d < n else "cut")
            self.assertEqual(len(a.cut), n)
            if a.witness:
                self.assertEqual(sum(e[i][2] for i in a.witness), d)

    def test_assigned_columns(self):
        e = [(0, 1, 0), (1, 0, 0), (0, 0, 2), (2, 1, 1), (1, 2, 0)]
        base, steps = contract(2, 1, 1, e)
        self.assertEqual(base, (0, 1))
        self.assertEqual(screen(2, 1, 1, e, 3).witness, (2, 4, 3))
        self.assertEqual(layered_flow(2, 1, 1, steps, 2), ([], ()))

    def test_load_accounting(self):
        n, d = 4, 7
        e = loop_corridors(n)
        _, steps = contract(n, n, n, e)
        walks = layered_flow(n, n, n, steps, d)[0]
        loads = Counter()
        for walk in walks:
            for part in split(walk):
                ports = [v for p in pieces(part)[1] for v in p]
                self.assertEqual(len(ports), len(set(ports)))
                loads.update(ports)
        self.assertEqual(max(loads.values()), d+1)
