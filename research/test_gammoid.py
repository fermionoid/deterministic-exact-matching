"""Regression tests for the representative and matching arguments."""
from collections import Counter
from itertools import combinations
import unittest

from gammoid import Gammoid, _choose, _limit
from tight_matching import (BASE, RED, BLUE, tight_spectrum, special_spectrum,
                            shore_example)
from verify_gammoid import Reference, check_graph, projection, subsets


class Linkages(unittest.TestCase):
    def test_zero_lengths_and_ties(self):
        arcs = [(0, 1), (1, 2), (1, 2), (2, 1), (1, 1)]
        net = Gammoid(5, arcs, [0, 3])
        self.assertEqual(net.boundary([2]), (0,))
        self.assertEqual(net.closure([2]), {0, 1, 2, 4})
        self.assertEqual(net.closure([]), {4})
        self.assertTrue(net.extends([3], [0]))
        self.assertFalse(net.extends([3], [3]))
        self.assertFalse(net.extends([4]))

    def test_growth_beyond_initial_cut(self):
        arcs = [(s, v) for s in range(3) for v in (4, 5)]
        net = Gammoid(6, arcs, range(4))
        self.assertEqual(net.boundary([4, 5]), (4, 5))
        self.assertTrue(net.extends([2, 3], [0, 1]))
        self.assertFalse(net.extends([4, 5], [0, 1]))
        self.assertIn(((0, 1), frozenset((0, 1))), net.signature([4, 5]))
        self.assertGreater(net.stats["growth_steps"], 0)

    def test_exceptional_lost_boundary_vertex(self):
        # Deleting the query boundary leaves 1 and 0 independent. The
        # retained predecessor 0 makes the singleton projection 1 fail.
        arcs = [(0, 3), (1, 3)]
        net = Gammoid(4, arcs, [0, 1, 2])
        ref = Reference(4, arcs, [0, 1, 2])
        y = frozenset([3])
        self.assertEqual(net.boundary(y), (3,))
        self.assertEqual(net.boundary([3, 1, 0]), (0, 1))
        self.assertTrue(net.extends([2, 0], y))
        self.assertFalse(net.extends([1, 0], y))
        bad = set(net.signature([1, 0]))
        obstacles = ref.forbidden((2, 0), y, 3, Counter())
        self.assertFalse(set(net.signature([2, 0])) & obstacles)
        self.assertTrue(bad & obstacles)
        self.assertFalse(any(len(idx) == 2 for idx, d in bad & obstacles))

    def test_three_positions(self):
        net = Gammoid(8, [(0, 4), (1, 4), (4, 5), (2, 5), (3, 6),
                          (5, 6), (6, 7), (7, 4)], range(4))
        rows = list(combinations(range(8), 3))
        costs = [((i*71+9) % 59)-32 for i in range(len(rows))]
        saved = net.representatives(rows, costs=costs)
        self.assertLess(len(saved), len(rows))
        for y in [()] + [(v,) for v in range(8)]:
            def optimum(ids):
                return min(((costs[i], i) for i in ids if net.extends(rows[i], y)),
                           default=None)
            self.assertEqual(optimum(range(len(rows))), optimum(saved))

    def test_priorities_and_truncation(self):
        net = Gammoid(10, [], range(10))
        rows = [(7,), (2,), (7,), (4,), (1,), (6,)]
        self.assertEqual(net.representatives(rows, 3, costs=[8,-1,-3,-1,4,9]), (2,1,3))
        self.assertEqual(net.representatives([(2, 2), (3, 6), (7, 8)], 2), (1,))
        self.assertEqual(net.representatives([(2, 3)], 1), ())
        self.assertEqual(net.representatives([]), ())
        self.assertEqual(net.representatives([(4, 2), (2, 4)], projected=True), (0,))

    def test_distinct_domains_trigger_filter(self):
        net = Gammoid(60, [], range(60))
        rows = [(2*i, 2*i+1) for i in range(30)]
        ids = net.representatives(rows, budget=4)
        self.assertEqual(len(ids), _limit(4, 2, False)+1)
        self.assertLess(len(ids), 30)
        self.assertTrue(net.stats["search_nodes"] > 0)
        for y in combinations(range(12), 2):
            self.assertTrue(any(net.extends(rows[i], y) for i in ids))

    def test_set_filter(self):
        sig = [{0, 1}, {2, 3}, {0, 2}, {3}, {2, 4}, {1}, {5}, {0, 1, 4}, set()]
        for b in range(5):
            ids = _choose(sig, b, Counter())
            for denied in subsets(range(6)):
                if len(denied) <= b:
                    def first(pool):
                        return next((i for i in pool if sig[i].isdisjoint(denied)), None)
                    self.assertEqual(first(ids), first(range(len(sig))))

    def test_invalid(self):
        net = Gammoid(4, [], range(4))
        for rows in [[(1,), (1, 2)], [()], [(-1,)], [(4,)]]:
            with self.assertRaises(ValueError):
                net.representatives(rows)
        with self.assertRaises(ValueError):
            net.representatives([(1,2)], costs=[])
        with self.assertRaises(ValueError):
            net.representatives([(0,1)], 3, projected=True)
        with self.assertRaises(ValueError):
            net.signature([0,0])
        with self.assertRaises(ValueError):
            Gammoid(2, [(1, 2)], [])
        self.assertGreater(projection(2)['balances'], 0)


class TightGraphs(unittest.TestCase):
    def test_triangle_chain(self):
        n, rows = shore_example(2)
        result = tight_spectrum(n, rows)
        self.assertTrue(result.complete)
        self.assertEqual(set(result.witnesses), {0, 2, 4})
        self.assertEqual(result.statistics['representatives'], 8)
        self.assertEqual(result.statistics['same_flat'], 16)

    def test_an_excess_is_not_a_negative(self):
        edges = [(0,1,BASE),(2,3,BASE),(0,2,RED),(1,3,RED)]
        result = tight_spectrum(4, edges)
        self.assertFalse(result.complete)
        self.assertEqual(set(result.witnesses), {0})
        self.assertEqual(special_spectrum(4, edges, 1), {})
        self.assertEqual(special_spectrum(4, edges, 2), {2:(2,3)})

    def test_two_pins_needed_in_relaxation(self):
        # A triangle and three singletons can each expose a vertex. Both
        # remaining vertices of the triangle can also use the two hubs.
        edges = [(0,1,BASE),(1,2,BASE),(2,0,BASE)]
        edges += [(v, h, BASE) for v in range(6) for h in (6, 7)]
        edges += [(0,3,BLUE), (4,5,RED)]
        self.assertEqual(tight_spectrum(8, edges).required_special, 1)
        self.assertEqual(set(special_spectrum(8, edges, 2)), {1})
        check_graph(8, edges, [0, 1])

    def test_two_shores_and_factor_critical_parts(self):
        edges = [(0,1,BASE),(1,2,BASE),(0,2,BASE),(3,4,BASE),(3,5,BASE),
                 (2,3,BASE),(0,4,BLUE),(1,4,RED),(0,5,RED)]
        check_graph(6, edges, [0,1,2])
        self.assertEqual(set(tight_spectrum(6, edges).witnesses), {0,1})

    def test_empty_and_parallel(self):
        self.assertEqual(tight_spectrum(0, []).witnesses, {0:()})
        self.assertEqual(tight_spectrum(1, []).witnesses, {})
        self.assertEqual(tight_spectrum(4, []).witnesses, {})
        self.assertEqual(tight_spectrum(2, [(0,1,RED),(1,0,BLUE),
                                           (0,1,RED)]).witnesses, {0:(1,),1:(0,)})
        for edge in [(0,0,0), (1,2,3), (-1,1,0), (0,2,1)]:
            with self.assertRaises(ValueError):
                tight_spectrum(2,[edge])


if __name__ == "__main__":
    unittest.main()
