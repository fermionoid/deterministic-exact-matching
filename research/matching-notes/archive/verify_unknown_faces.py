"""Independent enumeration for unknown_faces.md and unknown_face_solver.bounded.

Use Python 3.9+ with networkx.  The reference code works only with lists of
actual matchings.  It does not call matching optimization or any face routine.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import gcd, lcm
from random import Random


def enumerate_pm(n, edges):
    """Map a sorted tuple of original edge IDs to its total cost."""
    adj = [[] for _ in range(n)]
    for i, (u, v, _) in enumerate(edges):
        if u != v:
            adj[u].append((v, i))
            adj[v].append((u, i))
    result = {}

    def visit(free, used, cost):
        if not free:
            result[tuple(sorted(used))] = cost
            return
        u = min(free)
        for v, i in adj[u]:
            if v in free:
                visit(free - {u, v}, used + (i,), cost + edges[i][2])

    visit(set(range(n)), (), 0)
    return result


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def relations(rows):
    """Integer basis over Q for linear dependencies of the supplied rows."""
    basis = {}
    for i, row in enumerate(rows):
        v = list(map(Fraction, row))
        coeff = [Fraction(int(i == j)) for j in range(len(rows))]
        for p, (b, g) in basis.items():
            t = v[p]
            if t:
                v = [x - t * y for x, y in zip(v, b)]
                coeff = [x - t * y for x, y in zip(coeff, g)]
        p = next((j for j, x in enumerate(v) if x), None)
        if p is None:
            den = lcm(*(x.denominator for x in coeff))
            yield tuple(int(x * den) for x in coeff)
        else:
            t = v[p]
            basis[p] = ([x / t for x in v], [x / t for x in coeff])


def exposed_subsets(indices, equations):
    """Enumerate ALL optimal sets of real affine objectives on a finite set.

    Subtract the minimum.  Its values form a nonnegative vector orthogonal
    to every affine dependency.  Intersect the positive orthant with these
    equations one at a time.  Keep rays on the hyperplane and cancel each
    positive ray against each negative one.  This generates the intersection:
    any nonnegative sum with total zero can pair its two signs until exhausted.
    The possible positive supports are exactly unions of generator supports.
    Including the zero vector retains the whole face.
    """
    t = len(indices)
    rays = {tuple(int(i == j) for i in range(t)) for j in range(t)}
    for eq in equations:
        zero, pos, neg = set(), [], []
        for ray in rays:
            val = sum(x * y for x, y in zip(eq, ray))
            if val:
                (pos if val > 0 else neg).append((ray, val))
            else:
                zero.add(ray)
        for p, a in pos:
            for q, b in neg:
                ray = tuple(a * y - b * x for x, y in zip(p, q))
                scale = gcd(*ray)
                zero.add(tuple(x // scale for x in ray))
        # Inside a coordinate nonnegative cone cut out by equations, the
        # extreme rays have inclusion-minimal supports.  Subtracting a
        # suitable multiple of a smaller support makes one coordinate zero.
        rays = set()
        supports = []
        for ray in sorted(zero, key=lambda v: sum(x > 0 for x in v)):
            support = sum(1 << i for i, x in enumerate(ray) if x)
            if not any(s & support == s for s in supports):
                rays.add(ray)
                supports.append(support)
    whole = sum(1 << i for i in indices)
    faces = {whole}
    for ray in rays:
        support = sum(1 << i for i, x in zip(indices, ray) if x)
        faces.update([f & ~support for f in faces])
    return faces - {0}


class TinyPolytope:
    """Enumerate affine cuts on small matching tables, including nonfaces."""

    def __init__(self, m, table):
        self.rows = [(1,) + tuple(int(e in M) for e in range(m)) for M in table]
        self.cost = tuple(table.values())
        self.whole = (1 << len(table)) - 1
        self.by_edge = [
            sum(1 << i for i, M in enumerate(table) if e in M) for e in range(m)
        ]
        self._relations = {}
        self._faces = {}

    def dependencies(self, U):
        if U not in self._relations:
            self._relations[U] = tuple(relations([self.rows[i] for i in bits(U)]))
        return self._relations[U]

    def faces(self, U):
        if U not in self._faces:
            self._faces[U] = exposed_subsets(tuple(bits(U)), self.dependencies(U))
        return self._faces[U]

    def strip(self, U, target):
        """Check (1) by exact midpoints, independently of Farey enumeration."""
        diffs = [self.cost[i] - target for i in bits(U)]
        if 0 in diffs:
            return False
        poles = sorted({Fraction(p, abs(d)) for d in diffs
                        for p in range(abs(d) + 1)})
        for a, b in zip(poles, poles[1:]):
            slope = (a + b) / 2
            rhs = [(slope.numerator * d) // slope.denominator for d in diffs]
            if all(sum(x * y for x, y in zip(eq, rhs)) == 0
                   for eq in self.dependencies(U)):
                return True
        return False

    def leaf(self, F, target, tail):
        """Test the two sufficient leaf rules on an original nonempty face."""
        samples = set()
        for size in range(min(2 * tail, len(self.by_edge)) + 1):
            for pin in combinations(self.by_edge, size):
                restricted = F
                for contains in pin:
                    restricted &= contains
                if restricted:
                    costs = [self.cost[i] for i in bits(restricted)]
                    samples.update((min(costs), max(costs)))
        if target in samples:
            return True
        if min(sum(v < target for v in samples), sum(v > target for v in samples)) <= tail:
            assert all(self.cost[i] != target for i in bits(F))
            return True
        return self.strip(F, target)

    def depth(self, target, tail):
        """Minimum depth using the stated sufficient tests, excluding lucky hits.

        Only original faces contained in U matter for the leaf condition.
        In contrast, the NEXT cut may use any face of conv(U), even if U is
        the complement of a preceding query and isn't itself an original face.
        """
        bad = [F for F in self.faces(self.whole) if not self.leaf(F, target, tail)]
        cache = {}

        def possible(U, k):
            if (U, k) not in cache:
                if not any(F & U == F for F in bad):
                    cache[U, k] = True
                elif not k:
                    cache[U, k] = False
                else:
                    vertices = tuple(bits(U))
                    low = min(self.cost[i] for i in vertices)
                    first = sum(1 << i for i in vertices if self.cost[i] == low)
                    faces = self.faces(U)
                    assert first in faces
                    cache[U, k] = any(
                        possible(F, k - 1) and possible(U ^ F, k - 1)
                        for F in [first] + sorted(faces - {first}) if F != U
                    )
            return cache[U, k]

        return next(k for k in range(len(self.rows) + 1) if possible(self.whole, k))


def run_case(bounded, n, edges, stats, targets=None, tests=((0, 0), (1, 0)),
             known_depth=None, max_table=8):
    edges = tuple(edges)
    table = enumerate_pm(n, edges)
    tiny = TinyPolytope(len(edges), table) if len(table) <= max_table else None
    stats["graphs"] += 1
    stats["matchings"] += len(table)
    if tiny is not None:
        stats["tiny"] += 1
        stats["root faces"] += len(tiny.faces(tiny.whole))
    if targets is None:
        targets = range(n // 2 + 1)
    for target in targets:
        exists = target in table.values()
        depths = {}
        for depth, tail in tests:
            if tiny is not None and tail not in depths:
                depths[tail] = tiny.depth(target, tail)
                stats["tree depth %d" % depths[tail]] += 1
            promise = depth >= depths.get(tail, float("inf"))
            if known_depth is not None:
                promise |= depth >= known_depth
            counters = {}
            status, witness = bounded(n, edges, target, depth=depth, tail=tail,
                                      stats=counters)
            details = (n, edges, target, depth, tail, status, witness, depths, table)
            assert status in ("YES", "NO", "UNKNOWN"), details
            if status == "YES":
                assert witness is not None and table.get(tuple(sorted(witness))) == target, details
            else:
                assert witness is None, details
                assert status == "UNKNOWN" or not exists, details
            if promise:
                assert status != "UNKNOWN", details
                stats["promised"] += 1
                if tiny is not None and depths[tail] > 0:
                    stats["promised positive depth"] += 1
            stats["calls"] += 1
            stats[status] += 1
            stats.update(counters)


def switches(count):
    return [(2 * i, 2 * i + 1, w) for i in range(count) for w in (0, 1)]


def main():
    from unknown_face_solver import bounded

    rng = Random(20261213)
    stats = Counter()
    cube = TinyPolytope(6, enumerate_pm(6, switches(3)))
    assert len(cube.faces(cube.whole)) == 27
    # Removing 000 creates a new triangular face 100,010,001.
    assert 22 not in cube.faces(255) and 22 in cube.faces(254)
    assert cube.depth(1, 0) == 1

    run_case(bounded, 0, [], stats, targets=(-1, 0, 1))
    run_case(bounded, 3, [(0, 1, 1), (1, 2, 1)], stats)
    run_case(bounded, 2, [(0, 0, 1), (1, 0, 1), (1, 1, 0), (0, 1, 0)], stats)
    for n in (2, 4):
        pairs = list(combinations(range(n), 2))
        for colors in product((-1, 0, 1), repeat=len(pairs)):
            E = [(u, v, c) for (u, v), c in zip(pairs, colors) if c >= 0]
            run_case(bounded, n, E, stats)

    # Diagonal blue assignment edges.  Cost 1 is impossible.  No strict
    # strip works on the six permutations, but the minimum separates 0.
    assignment = [(i, 3 + j, int(i != j)) for i in range(3) for j in range(3)]
    rich = ((0, 0), (1, 0), (0, 1))
    for extra in ([], [(0, 1, 1), (3, 4, 1)]):
        E = assignment + extra
        t = TinyPolytope(len(E), enumerate_pm(6, E))
        assert t.depth(1, 0) == 1 and t.depth(1, 1) == 0
        run_case(bounded, 6, E, stats, tests=rich)

    # A strict strip excludes 1 between the two attainable even costs.
    run_case(bounded, 4, [(0, 1, 0), (1, 2, 1), (2, 3, 0), (3, 0, 1)],
             stats, targets=(1,), tests=rich)
    run_case(bounded, 6, switches(3), stats, tests=rich)
    # Target 2 on the four-cube requires two queries for these leaf rules.
    # On any larger cube removing levels 0,1 also gives a depth-two tree.
    cube4 = TinyPolytope(8, enumerate_pm(8, switches(4)))
    assert len(cube4.faces(cube4.whole)) == 81 and cube4.depth(2, 0) == 2
    deeper = ((0, 0), (1, 0), (2, 0))
    run_case(bounded, 8, switches(4), stats, targets=(2,), tests=deeper, max_table=16)
    run_case(bounded, 10, switches(5), stats, targets=(2,), tests=deeper, known_depth=2)
    # More nonbipartite failures.  No simple graph with just one blue PM
    # and every other edge red can reach cost 1.  Its unique minimum is
    # an allowed first query and its complement lies above the target.
    for _ in range(12):
        E = assignment + [(i, j, 1) for offset in (0, 3)
                          for i, j in combinations(range(offset, offset + 3), 2)
                          if rng.randrange(3)]
        rng.shuffle(E)
        run_case(bounded, 6, E, stats, targets=(1,), tests=rich, known_depth=1)

    for n in (6, 8, 10):
        for _ in range(16):
            E = []
            for _ in range(2 + rng.randrange(2)):
                vertices = list(range(n))
                rng.shuffle(vertices)
                E.extend((u, v, rng.randrange(2))
                         for u, v in zip(vertices[::2], vertices[1::2]))
            if rng.randrange(2):
                E.append(rng.choice(E))
            run_case(bounded, n, E, stats, tests=rich, targets=(1, n // 4 + 1))
    print(dict(stats))


if __name__ == "__main__":
    main()
