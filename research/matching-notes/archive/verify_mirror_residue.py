"""Check sparse certificates and PM residues independently. Use --full for more."""
from collections import Counter
from itertools import combinations, product
from random import Random
from sys import argv

if __package__:
    from .mirror_residue import sparse
else:
    from mirror_residue import sparse


def needed(n, edges, q):
    """Try all potentials up to a common shift, then choose the best global t."""
    active = [(u, v, w) for u, v, w in edges if u != v]
    if not active:
        return 0
    best = len(active)
    for tail in product(range(q), repeat=n - 1):
        f = (0,) + tail
        counts = Counter((w + f[u] + f[v]) % q for u, v, w in active)
        best = min(best, len(active) - max(counts.values()))
        if not best:
            break
    return best


def all_pm(n, edges):
    """Branch on the smallest free vertex and every incident edge copy."""
    adj = [[] for _ in range(n)]
    for e, (u, v, _) in enumerate(edges):
        if u != v:
            adj[u].append((v, e))
            adj[v].append((u, e))

    def visit(free, weight):
        if not free:
            yield weight
            return
        u = min(free)
        for v, e in adj[u]:
            if v in free:
                yield from visit(free - {u, v}, weight + edges[e][2])

    return visit(set(range(n)), 0)


def check(n, E, q, stats, budget=None):
    stats["instances"] += 1
    if budget is None:
        budget = needed(n, E, q)
        stats["exhaustive potentials"] += 1
    expected = {w % q for w in all_pm(n, E)}
    for s in range(max(0, budget - 1), budget + 2):
        result = sparse(n, iter(E), q, s)
        stats["calls"] += 1
        if s < budget:
            assert result is None, (n, E, q, s, result)
            stats["no certificate"] += 1
            continue
        assert result is not None and set(result) == expected, (n, E, q, s, result, expected)
        if not result:
            stats["certified empty"] += 1
        for r, M in result.items():
            assert isinstance(M, tuple) and all(0 <= e < len(E) for e in M)
            assert sorted(v for e in M for v in E[e][:2]) == list(range(n))
            assert sum(E[e][2] for e in M) % q == r
            stats["witnesses"] += 1


def main():
    full = "--full" in argv
    stats = Counter()
    check(0, [], 1, stats)
    check(2, [(0, 0, 1), (1, 1, 2)], 4, stats)
    check(4, [(1, 0, 1), (0, 1, -1), (1, 0, 0), (0, 0, 4)], 6, stats)
    # Two triangles with leaves can each be matched. Modulo an even q they
    # require incompatible parities of t, despite being separate components.
    triangles = [(u + i, u + (i + 1) % 3, u // 4) for u in (0, 4) for i in range(3)]
    triangles += [(0, 3, -2), (4, 7, 4)]
    for q in (2, 3, 4):
        assert needed(8, triangles, q) == (q % 2 == 0)
        check(8, triangles, q, stats)

    # For four vertices each unordered pair can be absent, blue, red, or both.
    for n in (2, 4):
        pairs = list(combinations(range(n), 2))
        for pattern in product(range(4 if full else 3), repeat=len(pairs)):
            E = [(u, v, w) for (u, v), mask in zip(pairs, pattern)
                 for w in (0, 1) if mask & (1 << w)]
            for q in (range(1, 7) if full else (2, 3, 4)):
                check(n, E, q, stats)

    rng = Random(613029)
    for n in (6, 8, 10):
        for i in range(60 if full else 8):
            q = rng.randint(2, {6: 6, 8: 4, 10: 3}[n])
            E = [(rng.randrange(n), rng.randrange(n), rng.randrange(-16, 17))
                 for _ in range(n + 2)]
            if i % 2:
                E.extend((u, u + 1, rng.randrange(-5, 6)) for u in range(0, n, 2))
            rng.shuffle(E)
            check(n, E, q, stats)

    # A complete graph with a known assignment and three conflicting pairs
    # of parallel copies has minimum budget exactly three. Exercise huge q.
    for q in ((1 << 137) + 42, (1 << 111) - 1, 12):
        n = 10
        f = [rng.randrange(-q, q) for _ in range(n)]
        E = [(u, v, 1 - f[u] - f[v]) for u, v in combinations(range(n), 2)]
        for u, v, delta in ((0, 1, 1), (2, 3, 2), (5, 2, 4)):
            E.append((v, u, 1 - f[u] - f[v] + delta))
        rng.shuffle(E)
        check(n, E, q, stats, budget=3)

    for args in [(3, [], 2, 0), (2, [(0, 2, 0)], 3, 0), (0, [], 0, 0),
                 (0, [], 3, -1), (2, [(0, 1, 0.5)], 3, 0)]:
        try:
            sparse(*args)
        except ValueError:
            stats["invalid inputs"] += 1
        else:
            raise AssertionError(args)
    print(dict(stats))


if __name__ == "__main__":
    main()
