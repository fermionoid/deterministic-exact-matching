from itertools import product
from random import Random
from unittest import TestCase

from ascent import _walk, budget, screen
from group_walk import solve
from layered import Step, layered_flow, split, threshold
from test_layered import loop_corridors
from verify_walks import check_ascent, verify_instance


class AscentTest(TestCase):
    def test_bound(self):
        for d in range(30):
            self.assertEqual(budget(d), sum((d-r)*(r+1)**2 for r in range(d)))
            self.assertLessEqual(threshold(d), (d+1)*budget(d)+1)
        self.assertEqual([threshold(i) for i in range(3)], [1, 2, 19])
        with self.assertRaises(ValueError):
            budget(-2)

    def test_many_loops(self):
        for k, d in product(range(1, 9), range(6)):
            ans = check_ascent(k, k, k, loop_corridors(k), d)
            self.assertEqual(ans.witness is not None, d < k)

    def test_multi_layer_sinks(self):
        # The sink can be used at two distinct levels.
        arcs = [Step(1, 3, 1, 0), Step(2, 3, 2, 1)]
        self.assertEqual(len(layered_flow(1, 2, 1, arcs, 2, levels={1, 2})[0]), 2)
        self.assertEqual(len(layered_flow(1, 2, 1, arcs, 2, levels={0, 1})[0]), 1)
        with self.assertRaises(ValueError):
            layered_flow(1, 2, 1, arcs, 2, levels={3})

    def test_first_positive_matters(self):
        seq = (2, 0, 1, 1, 0, 3)
        arcs = tuple(Step(a, b, cost, pos) for pos, (a, b, cost) in
                     enumerate(zip(seq, seq[1:], (0, 2, 1, 0, 0))))
        self.assertEqual([sum(e.cost for e in c) for c in split(arcs)], [0, 1, 2])
        self.assertIsNotNone(_walk(2, 1, 1, arcs, {2}))
        self.assertIsNone(_walk(2, 1, 1, arcs, {1}))

    def test_fresh_costs(self):
        e = [(i, i, 0) for i in range(4)]
        e += [(0, 1, 4), (1, 0, 4), (1, 1, 1), (1, 4, 1), (2, 1, 1),
              (3, 2, 1), (3, 3, 1), (4, 1, 0), (4, 5, 1), (5, 0, 2),
              (5, 2, 1), (5, 4, 0)]
        ans = check_ascent(4, 2, 2, e, 10)
        self.assertEqual(ans.status, "cut")
        self.assertEqual(len(ans.rounds), 2)

    def test_inconclusive(self):
        e = [(0, 0, 0), (1, 1, 0), (0, 0, 2)]
        ans = screen(1, 1, 1, e, 2)
        self.assertEqual((ans.status, ans.separator), ("cut", frozenset()))
        self.assertEqual(sum(e[i][2] for i in (1, 2)), 2)

    def test_empty_base(self):
        self.assertEqual(screen(0, 1, 1, [(0, 0, 2)], 2).witness, (0,))
        self.assertEqual(screen(0, 1, 1, [], 1).status, "cut")
        with self.assertRaises(ValueError):
            screen(1, 1, 1, [], 2)


class GroupWalkTest(TestCase):
    def test_repetition(self):
        e = [(1, 0, (0,)), (0, 2, (0,)), (0, 0, (1,))]
        for t in (1, 2):
            ans = solve(1, 1, 1, e, (3,), (t,))
            self.assertIsNone(ans.path)
            self.assertEqual(len(ans.separator), 1)
        self.assertEqual(solve(1, 1, 1, e, (3,), (0,)).path, (0, 1))

    def test_free_endpoints_and_parallel(self):
        e = [(2, 0, (1, 0)), (2, 0, (0, 0)), (0, 4, (-1, 2)), (1, 1, (0, 1))]
        a = solve(2, 2, 2, e, (2, 3), (1, 0))
        self.assertEqual(a.path, (1, 2))
        self.assertEqual(a.cycles, ((3,),))

    def test_direct_and_empty(self):
        self.assertEqual(solve(0, 1, 1, [(0, 1, ())], (), ()).path, (0,))
        self.assertIsNone(solve(0, 1, 1, [], (2,), (1,)).path)
        with self.assertRaises(ValueError):
            solve(0, 1, 1, [(1, 0, (0,))], (3,), (0,))

    def test_dag_and_quotient(self):
        edges = [(i, i+1, (0,)) for i in range(3)]
        edges += [(i, j, ((i+j) % 3,)) for i, j in zip(range(4, 8), range(4))]
        edges += [(i, i+8, (1,)) for i in range(4)]
        out = verify_instance(4, 4, edges, (3,), Random(16), dag=True)
        self.assertEqual(out["cut_verified"], 3)
        # A full cycle subgroup and many terminals, no target extension.
        e = [(i, 0, (0,)) for i in range(1, 7)]
        e += [(0, j, (0,)) for j in range(7, 13)]
        e += [(0, 0, (1,))]
        out = verify_instance(1, 6, e, (2,), Random(71))
        self.assertEqual(out["missing"], 1)
