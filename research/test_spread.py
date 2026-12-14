"""Witness and separator checks for spread.py."""
from collections import Counter
from itertools import product
from unittest import TestCase

from spread import _batch, _choices, _complete, _parts, _round, _shortest, screen


def enumerate_matchings(n, edges):
    rows = [[] for _ in range(n)]
    for e in sorted(set(edges)):
        rows[e[0]].append(e)
    def visit(used, selected):
        if len(selected) == n:
            yield tuple(selected)
        else:
            for e in rows[len(selected)]:
                if e[1] not in used:
                    yield from visit(used | {e[1]}, selected+[e])
    return list(visit(set(), []))


def check(n, edges, targets):
    matchings = enumerate_matchings(n, edges)
    cost = {m: sum(e[2] for e in m) for m in matchings}
    result = Counter()
    for t in targets:
        s = screen(n, edges, t)
        result[s.status] += 1
        if not matchings:
            assert s.minimum is None and s.status == 'no'
            continue
        assert cost[s.minimum] == min(cost.values())
        k = t-cost[s.minimum]
        if s.status == 'yes':
            assert cost[s.witness] == t
            continue
        if s.status == 'no':
            assert t not in cost.values()
            continue
        assert s.status == 'hit' and s.hit and s.witness is None
        assert set(s.hit) <= set(s.minimum)
        reach = {0}
        for x in range(1, k+1):
            if any(x-g in reach for g in s.generators):
                reach.add(x)
        assert k not in reach
        for m, w in cost.items():
            if set(s.hit) <= set(m) and w <= t:
                assert w-cost[s.minimum] in reach
    return result


class SpreadTest(TestCase):
    def test_empty(self):
        check(0, [], [-1, 0, 1])
        check(1, [], [0, 1])
        with self.assertRaises(ValueError):
            screen(2, [(1, 2, 0)], 0)

    def test_signed_parallel(self):
        big = 10**45
        edges = [(0, 1, -big), (0, 1, 2-big), (1, 0, big),
                 (0, 0, 7), (1, 1, -4), (0, 0, 8)]
        check(2, edges, range(-1, 7))

    def test_shortest_computes_walk_not_simple_cycle(self):
        arcs = [(0, 0, 1), (0, 1, 0), (1, 0, 3)]
        v, walk = _shortest(2, arcs, set(), [1, 2], 2)
        self.assertEqual((v, len(walk)), (2, 2))
        self.assertEqual(_parts(walk)[1], [[0], [0]])
        self.assertIsNone(_shortest(2, arcs, {0}, [1, 2], 2)[1])

    def test_hit_can_be_positive(self):
        edges = [(0, 0, 0), (1, 1, 0), (0, 0, 1), (0, 1, 1), (1, 0, 1)]
        check(2, edges, [0, 1, 2])
        self.assertEqual(screen(2, edges, 2).status, "hit")
        self.assertIn(2, [sum(e[2] for e in m) for m in enumerate_matchings(2, edges)])

    def test_hit_can_be_negative(self):
        edges = [(i, i, 0) for i in range(3)] + [(0, 0, 1)]
        check(3, edges, [0, 1, 2])
        self.assertEqual(screen(3, edges, 2).status, "hit")

    def test_cut_on_long_path(self):
        n = 40
        arcs = [(i, (i+1) % n, int(i == 0)) for i in range(n)]
        cut = _round(n, arcs, set(), [1]*n, 1, 1, 2)
        self.assertEqual(len(cut), 1)
        self.assertIsNone(_shortest(n, arcs, cut, [1]*n, 1)[1])

    def test_spread_and_product(self):
        n = 128
        arcs = [(i, i, 1) for i in range(n)]
        batch, add = _batch(n, arcs, set(), 1, 16, 4)
        self.assertFalse(add)
        self.assertEqual(len(batch), 16*n.bit_length())
        self.assertLessEqual(max(Counter(batch).values())*16, 3*len(batch))
        self.assertEqual(len(list(_choices([('abcd', 2), ('efg', 1), ('xy', 2)]))), 18)
        self.assertEqual(len(list(_choices([('abcd', 3)]))), 4)

    def test_reroute(self):
        # The horizontal and vertical choices meet at 4. Blue rerouting
        # sends 3 to 7 and 1 to 5 through the two opposite corners.
        a = [(i, i, 0) for i in range(9)]
        a += [(i, i+1, 0) for i in range(9) if i % 3 < 2]
        a += [(i, i+3, 0) for i in range(6)]
        p, q = (5, 3, 1), (7, 1, 1)
        lifted = {e: e for e in a+[p, q]}
        result = _complete(9, lifted, [(p,), (q,)])
        self.assertEqual(len(result), 9)
        self.assertEqual({j for _, j, _ in result}, set(range(9)))
        self.assertEqual(sum(w for _, _, w in result), 2)
        self.assertIsNone(_complete(9, lifted, [(p,), (p,)]))

    def test_small_parallel(self):
        for mask in product(range(4), repeat=4):
            edges = [(i//2, i % 2, w) for i, u in enumerate(mask) for w in range(2)
                     if u & (1 << w)]
            check(2, edges, range(3))
