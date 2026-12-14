"""Direct checks of group compression, including the inverse direction."""
import unittest
from itertools import combinations, permutations, product
from random import Random
from small_support import Sums


def exhaustive(n, edges, orders):
    def normalize(a):
        return tuple(v % m if m else v for v, m in zip(a, orders))
    ans = set()
    for p in permutations(range(n)):
        for choice in product(*([w for a, b, w in edges if (a, b) == (i, j)]
                                for i, j in enumerate(p))):
            ans.add(normalize(sum(x[k] for x in choice) for k in range(len(orders))))
    return ans


def verify(orders, n, edges, blocked, limit=None):
    s = Sums(orders)
    total = exhaustive(n, edges, orders)
    blocked = {tuple(x % m if m else x for x, m in zip(value, orders)) for value in blocked}
    found = s.outside(n, iter(edges), blocked)
    assert (found is None) == (total <= blocked), (orders, n, edges, blocked, total, found)

    def check(assignment, allowed):
        assert all(x in edges for x in assignment)
        assert sorted(i for i, _, _ in assignment) == list(range(n))
        assert sorted(j for _, j, _ in assignment) == list(range(n))
        sums = exhaustive(n, assignment, orders)
        assert len(sums) == 1 and sums <= allowed

    if found is not None:
        check(found, total-blocked)
    if limit is not None:
        got = s.first(n, edges, limit)
        assert got.keys() <= total and len(got) == min(limit, len(total))
        for value, matching in got.items():
            check(matching, {value})


def check_model(orders, b):
    s = Sums(orders)
    group, f = s.model(b)
    assert len(f) == len(set(f.values())) == len(set(map(s.norm, b)))
    left, right = {}, {}
    for trip in product(f, repeat=3):
        x = s._total(trip)
        y = group.total(f[k] for k in trip)
        assert left.setdefault(x, y) == y and right.setdefault(y, x) == x
    return group.orders


class Tests(unittest.TestCase):
    def test_all_relations(self):
        for orders in [(2, 2), (6,), (2, 4), (3, 3), (2, 2, 2)]:
            vals = list(product(*(range(m) for m in orders)))
            for k in range(4):
                for b in combinations(vals[1:], k):
                    check_model(orders, [vals[0], *b])
        self.assertEqual(check_model((2, 2), [(0, 0), (0, 1), (1, 0)]), (2, 2))
        self.assertEqual(check_model((0,), [(-5,), (7,)]), (4,))

    def test_empty(self):
        for orders in [(), (1,), (0, 3)]:
            for b in [[], [(0,)*len(orders)]]:
                verify(orders, 0, [], b, 3)
                verify(orders, 2, [], b, 3)

    def test_small_domain(self):
        for choice in product([None, -1, 1, 4], repeat=4):
            edges = [(i//2, i % 2, (v,)) for i, v in enumerate(choice) if v is not None]
            verify((0,), 2, edges, [(-2,), (0,), (2,)], 2)

    def test_first_requires_new_matching(self):
        # The values 0,1 are represented by 0,1 in Z/4. A matching
        # flipping all four pairs has actual value 4 and code 0.
        # Self-reduction must also handle this non-injective off-set map.
        edges = [(i, i, (x,)) for i in range(4) for x in range(2)]
        for b in [[(0,), (1,)], [(0,), (1,), (2,), (3,)]]:
            verify((0,), 4, edges, b, 5)

    def test_parallel_and_integer_translates(self):
        big = 10**90+31
        orders = (0, 5*big, 2)
        edges = [(0, 0, (big, 0, 0)), (0, 0, (big, 5*big, 2)), (0, 1, (1, 1, 1)),
                 (1, 1, (-big, 0, 0)), (1, 0, (-1, -1, 1)), (1, 1, (-big, big, 1))]
        verify(orders, 2, edges, [(0, 0, -2)], 4)
        verify(orders, 2, edges, [(0, 0, 0), (0, -4*big, 1)], 4)

    def test_random_translated(self):
        rng = Random(19183)
        for orders in [(0, 4), (7,), (2, 2), (0, 0, 10**50)]:
            for n in range(1, 6):
                for _ in range(6):
                    edges = [(i, j, tuple(rng.randrange(-5, 6) for _ in orders))
                             for i, j in product(range(n), repeat=2)
                             if i == j or rng.random() < .41]
                    total = sorted(exhaustive(n, edges, orders))
                    verify(orders, n, edges, total[:3], 3)
                    verify(orders, n, edges, total[:2])

    def test_validation(self):
        with self.assertRaises(ValueError):
            Sums((-1,))
        for e in [[(0, 1, (0,))], [(0, 0, (0, 0))]]:
            with self.assertRaises(ValueError):
                Sums((0,)).outside(1, e, [])
        with self.assertRaises(ValueError):
            Sums((0,)).first(1, [], -1)


if __name__ == "__main__":
    unittest.main()
