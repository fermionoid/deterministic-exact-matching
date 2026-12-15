"""Check Edmonds matching against a vertex-subset recurrence."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from random import Random
from sys import argv

from unweighted import maximum


def optimum(n, edges):
    neighbors = [0] * n
    for edge in edges:
        u, v = edge[:2]
        if u != v:
            neighbors[u] |= 1 << v
            neighbors[v] |= 1 << u

    @lru_cache(None)
    def visit(mask):
        if not mask:
            return 0
        x = mask.bit_length() - 1
        rest = mask ^ (1 << x)
        best = visit(rest)  # x can remain unmatched
        options = neighbors[x] & rest
        while options:
            y = options & -options
            options ^= y
            best = max(best, 1 + visit(rest ^ y))
        return best

    return visit((1 << n) - 1)


def check(n, edges, stats):
    result = maximum(n, edges)
    assert isinstance(result, tuple)
    assert all(0 <= i < len(edges) for i in result)
    vertices = [v for i in result for v in edges[i][:2]]
    assert len(set(vertices)) == 2 * len(result), (n, edges, result)
    expected = optimum(n, edges)
    assert len(result) == expected, (n, edges, result, expected)
    stats["graphs"] += 1
    stats["matched edges"] += len(result)
    if 2 * expected == n:
        stats["perfect"] += 1


def main():
    full = "--full" in argv
    stats = Counter()
    for n in range(7 if full else 6):
        pairs = list(combinations(range(n), 2))
        for m in range(len(pairs) + 1):
            for edges in combinations(pairs, m):
                check(n, edges, stats)
                stats["simple"] += 1

    # The stem is attached to a vertex that becomes outer on contraction.
    check(4, [(0, 1), (2, 0), (2, 1), (0, 3)], stats)
    check(8, [(0, 1), (2, 3), (4, 5), (6, 0), (6, 1),
              (1, 2), (3, 0), (0, 4), (5, 3), (2, 7)], stats)
    E = [(0, 0), (1, 0, -9), (0, 1, 42), (1, 1), (2, 2, 5)]
    check(3, E, stats)
    assert maximum(3, E) == (1,)
    rng = Random(62161)
    for n in range(1, 17):
        for i in range(80 if full else 10):
            prob = (i % 10) / 10
            edges = []
            for u in range(n):
                for v in range(u, n):
                    if rng.random() < prob:
                        edges.append((u, v, rng.randrange(-100, 101)))
                        if rng.randrange(3) == 0:
                            edges.append((v, u))
            rng.shuffle(edges)
            check(n, edges, stats)
            stats["random"] += 1
    for n, edges in [(-1, []), (3, [(3, 0)]), (1, [(-1, 0, 3)]), (2, [(0,)])]:
        try:
            maximum(n, edges)
        except ValueError:
            stats["rejected"] += 1
        else:
            raise AssertionError("invalid graph accepted")
    print(dict(stats))


if __name__ == "__main__":
    main()
