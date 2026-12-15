"""Independent checks of the endpoint-profile and lattice-search arguments.

The reference calculations use finite enumeration and subset recursion.
Pass --extended for additional type systems and integer feasibility tests.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from random import Random

from profiles import Profiles, TwinGraph, ring, thick_ring
from integer_sections import dot, eye, solve, times


def exact_counts(n, edges):
    """Every red count and an original-edge witness by vertex subsets."""
    adj = [[] for _ in range(n)]
    for index, (u, v, red) in enumerate(edges):
        adj[u].append((v, red, index))
        adj[v].append((u, red, index))

    @lru_cache(None)
    def dp(mask):
        if not mask:
            return {0: ()}
        v = (mask & -mask).bit_length()-1
        out = {}
        for u, z, j in adj[v]:
            if mask >> u & 1:
                for k, w in dp(mask ^ (1 << u) ^ (1 << v)).items():
                    out[k+z] = (j,)+w
        return out
    return dp((1 << n)-1)


def witness(n, edges, target, ans):
    assert len(ans) == n//2
    assert all(0 <= j < len(edges) for j in ans)
    assert sorted(x for j in ans for x in edges[j][:2]) == list(range(n))
    assert sum(edges[j][2] for j in ans) == target


def instance(n, edges, stats, *, types=None, links=None, limit=None):
    exact = exact_counts(n, edges)
    solver = Profiles(n, edges, types, links)
    stats["graphs"] += 1
    for k in range(n//2+1):
        result = solver.find(k, limit)
        if result.yes is None:
            assert limit is not None and result.dimension > limit
            stats["skipped"] += 1
            continue
        assert result.yes == (k in exact), (k, result, n, edges, types, links, exact)
        if result.yes:
            witness(n, edges, k, result.witness)
            stats["witnesses"] += 1
        for key in ("profiles", "queries", "slices", "cuts", "lower_dim"):
            stats[key] += result.stats.get(key, 0)
        stats["max_dim"] = max(stats["max_dim"], result.dimension or 0)
        stats["checked"] += 1


def four():
    stats = Counter()
    for mask in product(range(4), repeat=6):
        edges = [(u, v, z) for (u, v), a in zip(combinations(range(4), 2), mask)
                 for z in range(2) if a >> z & 1]
        instance(4, edges, stats)
    assert stats["checked"] == 4096*3
    return stats


def samples(count=250):
    rng = Random(48623)
    stats = Counter()
    for _ in range(count):
        n = rng.choice([6, 8, 10, 12])
        q = rng.randrange(1, 5)
        types = tuple(tuple(rng.sample(range(n), rng.randint(1, n))) for _ in range(q))
        links = tuple((i, j) for i in range(q) for j in range(i, q) if rng.random() < .43)
        red = {(*sorted((u, v)), 1) for i, j in links
               for u in types[i] for v in types[j] if u != v}
        blue = {(u, v, 0) for u, v in combinations(range(n), 2) if rng.random() < .35}
        edges = sorted(red | blue)
        if edges:
            edges.extend(rng.choices(edges, k=2))
        instance(n, edges, stats, types=types, links=links)
    return stats


def exact_deficiency(n, edges):
    neighbors = [0]*n
    for i, j in edges:
        neighbors[i] |= 1 << j
        neighbors[j] |= 1 << i

    @lru_cache(None)
    def miss(mask):
        if mask == 0:
            return 0
        i = (mask & -mask).bit_length()-1
        sub = mask ^ (1 << i)
        ans = 1+miss(sub)
        left = neighbors[i] & sub
        while left:
            bit = left & -left
            ans = min(ans, miss(sub ^ bit))
            left ^= bit
        return ans
    return miss((1 << n)-1)


def supports():
    """All 2+2 templates. Includes links, loops, overlapping neighborhoods and empty types."""
    stats = Counter()
    for mask in range(256):
        base = ((0, 1),) if mask & 1 else ()
        neighbors = tuple(tuple(j for j in range(2) if mask >> (1+2*i+j) & 1)
                          for i in range(2))
        links = tuple(pair for i, pair in enumerate(((0, 0), (0, 1), (1, 1)))
                      if mask >> (5+i) & 1)
        G = TwinGraph(2, base, neighbors, links)
        values = {}
        for y in product(range(5), repeat=2):
            D, s, _ = G.support(y)
            g, _ = G.expand(y)
            assert D == exact_deficiency(len(g), g.edges)
            values[y] = (D, s)
            stats["deficiencies"] += 1
        for y, (D, s) in values.items():
            for v, (E, _) in values.items():
                if all((a-b) % 2 == 0 for a, b in zip(y, v)):
                    assert E >= D+dot(s, v)-dot(s, y), (mask, y, v, D, E, s)
                    stats["supports"] += 1
                    if 0 in v:
                        stats["zero_tests"] += 1
    return stats


def lattice_checks(count=150):
    rng = Random(996523)
    stats = Counter()
    for _ in range(count):
        d = rng.choice([1, 2, 2, 3])
        b = rng.randint(1, 4)
        cuts = [(times(sign, row), b) for row in eye(d) for sign in (-1, 1)]
        extra = [(tuple(rng.randint(-8, 8) for _ in range(d)), rng.randint(-9, 12))
                 for _ in range(rng.randint(1, 8))]
        direct = {v for v in product(range(-b, b+1), repeat=d)
                  if all(dot(a, v) <= c for a, c in extra)}

        def sep(v):
            return next(((a, c) for a, c in extra if dot(a, v) > c), None)
        log = {}
        answer = solve(d, cuts, sep, log)
        assert (answer in direct if direct else answer is None), (d, cuts, extra, direct, answer)
        stats["tested"] += 1
        for key in log:
            stats[key] += log[key]
    return stats


def larger_dimension():
    """One red perfect matching on a complete graph, all other edges blue."""
    stats = Counter()
    for b in (5, 6):
        edges = [(i, j, int((i ^ 1) == j)) for i, j in combinations(range(2*b), 2)]
        instance(2*b, edges, stats)
    assert stats["max_dim"] == 5 and stats["witnesses"] == 11
    return stats


def ring_checks():
    for t in (3, 4, 7, 12, 20):
        n, edges = ring(t)
        solver = Profiles(n, edges)
        assert len(solver.span[1]) == 1
        for k in range(t+1):
            answer = solver.find(k)
            assert answer.yes == (k in (0, t)) and answer.dimension == 0
            if answer.yes:
                witness(n, edges, k, answer.witness)
    checks = 0
    for t, s in ((3, 1), (3, 2), (4, 2), (8, 3), (9, 4)):
        n, edges = thick_ring(t, s)
        solver = Profiles(n, edges)
        assert len(solver.types) == 2*t and len(solver.span[1]) == 1
        if n <= 24:
            assert set(exact_counts(n, edges)) == set(range(0, s*t+1, t))
        for k in range(n//2+1):
            out = solver.find(k, limit=0)
            assert out.yes == (k % t == 0 and k <= s*t)
            assert out.dimension == 0
            if out.yes:
                witness(n, edges, k, out.witness)
            checks += 1
    return checks


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--extended", action="store_true")
    extended = parser.parse_args().extended
    print("All four-vertex color masks", four())
    print("Overlapping types", samples(2400 if extended else 250))
    print("Twin graphs", supports())
    print("Integer search", lattice_checks(1200 if extended else 150))
    print("Additional queries on thick rings", ring_checks())
    if extended:
        print("Dimensions four and five", larger_dimension())
