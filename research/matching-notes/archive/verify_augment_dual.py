"""Independent minimum-cost DP and certificate checks for augment_dual.py."""

from collections import Counter
from functools import lru_cache
from itertools import combinations
from random import Random

if __package__:
    from .augment_dual import dual
else:
    from augment_dual import dual


def optimum(n, edges):
    adj = [[] for _ in range(n)]
    for u, v, w in edges:
        if u != v:
            adj[min(u, v)].append((max(u, v), w))

    @lru_cache(None)
    def visit(mask):
        if not mask:
            return 0
        u = (mask & -mask).bit_length() - 1
        best = None
        for v, w in adj[u]:
            if mask & (1 << v):
                tail = visit(mask ^ (1 << u) ^ (1 << v))
                if tail is not None and (best is None or tail + w < best):
                    best = tail + w
        return best

    return visit((1 << n) - 1)


def check(n, edges, base, stats):
    value = optimum(n, edges)
    if value is None:
        try:
            dual(n, edges, base)
        except ValueError as exc:
            assert "no perfect matching" in str(exc)
            stats["infeasible"] += 1
            return
        raise AssertionError((n, edges, base))

    y, z, W = dual(n, edges, base)
    assert isinstance(y, list) and len(y) == n and all(isinstance(t, int) for t in y)
    assert isinstance(z, dict) and isinstance(W, tuple)
    assert W == tuple(sorted(set(W))) and min(W) >= 0 and max(W) < len(edges)
    assert sorted(x for e in W for x in edges[e][:2]) == list(range(n))
    assert sum(edges[e][2] for e in W) == value
    assert sum(y) + sum(z.values()) == 2 * value
    for B, price in z.items():
        assert isinstance(B, frozenset) and 3 <= len(B) < n and len(B) % 2
        assert B <= set(range(n)) and isinstance(price, int) and price > 0
        assert all(B <= C or C <= B or B.isdisjoint(C) for C in z)
        for A, target in ((W, 1), (base, None)):
            crossing = sum((edges[e][0] in B) != (edges[e][1] in B) for e in A)
            assert crossing <= 1 if target is None else crossing == target
    for v in range(n):
        assert abs(y[v]) + sum(t for B, t in z.items() if v in B) <= value
    for e, (u, v, w) in enumerate(edges):
        if u == v:
            continue
        lhs = y[u] + y[v] + sum(t for B, t in z.items() if (u in B) != (v in B))
        assert lhs <= 2 * w
        if e in base or e in W:
            assert lhs == 2 * w

    # The symmetric difference must have no detached alternating cycles.
    diff = set(W) ^ set(base)
    reached = {edges[next(iter(diff))][0]}
    while True:
        before = len(reached)
        for e in diff:
            u, v, _ = edges[e]
            if u in reached or v in reached:
                reached.update((u, v))
        if before == len(reached):
            break
    assert len(reached) == len(diff) + 1
    if all(w == int(e not in base) for e, (_, _, w) in enumerate(edges)):
        assert value == len(set(W) - set(base))
        stats["distance"] += 1
    stats["valid"] += 1
    stats["positive blossoms"] += bool(z)
    stats["nested"] += any(B < C for B in z for C in z)
    stats["half-integral"] += any(t % 2 for t in y + list(z.values()))
    return y, z, W


def regressions(stats):
    assert check(2, [(0, 1, 1)], (), stats) == ([1, 1], {}, (0,))
    assert check(2, [(0, 0, 0), (1, 0, 3), (0, 1, 3)], (), stats)[2] == (1,)
    check(4, [(1, 2, 0), (0, 2, 0), (1, 3, 0), (0, 3, 0)], (0,), stats)
    # Three positive nested blossoms. Expansion must route through the
    # innermost blossom's non-base vertex to the second root.
    base = [(2, 3, 0), (4, 5, 0), (6, 7, 0)]
    edges = base + [(0, j, j // 2) for j in range(2, 8)] + [(2, 1, 14)]
    _, z, _ = check(8, edges, (0, 1, 2), stats)
    assert sorted(map(len, z)) == [3, 5, 7]
    assert dual(8, iter(edges), iter((2, 0, 1))) == dual(8, edges, (0, 1, 2))
    for n, edges, M in [
        (0, [], ()), (3, [], ()), (4, [], ()), (2, [(0, 1, -1)], ()),
        (4, [(0, 1, 1)], (0,)), (4, [(0, 0, 0)], (0,)), (2, [], (3,)),
        (6, [(0, 1, 0), (1, 2, 0)], (0, 1)),
    ]:
        try:
            dual(n, edges, M)
        except ValueError:
            continue
        raise AssertionError(("expected rejection", n, edges, M))


def exhaustive(stats):
    # All simple graphs with the specified near-perfect matching, up to n=6.
    for n in (2, 4, 6):
        base = [(u, u + 1) for u in range(2, n, 2)]
        extra = [e for e in combinations(range(n), 2) if e not in base]
        for mask in range(1 << len(extra)):
            edges = [(u, v, 0) for u, v in base]
            edges.extend((u, v, 1) for i, (u, v) in enumerate(extra) if mask & (1 << i))
            check(n, edges, tuple(range(len(base))), stats)


def randomized(stats):
    rng = Random(7112026)
    for n in range(4, 17, 2):
        for trial in range(180):
            def cost():
                if trial % 4 == 0:
                    return 1
                if trial % 4 == 1:
                    return rng.randrange(2)
                if trial % 4 == 2:
                    return rng.randrange(50)
                return rng.randrange(1 << 149)

            vertices = list(range(n))
            rng.shuffle(vertices)
            tagged = [((vertices[i], vertices[i + 1], 0), True) for i in range(2, n, 2)]
            rng.shuffle(vertices)
            tagged += [((vertices[i], vertices[i + 1], cost()), False)
                       for i in range(0, n, 2)]
            tagged += [((rng.randrange(n), rng.randrange(n), cost()), False)
                       for _ in range(rng.randrange(n * 4))]
            rng.shuffle(tagged)
            edges = [edge for edge, _ in tagged]
            base = tuple(i for i, (_, in_base) in enumerate(tagged) if in_base)
            check(n, edges, base, stats)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable the mathematical checks.")
    stats = Counter()
    regressions(stats)
    exhaustive(stats)
    randomized(stats)
    n = 4404
    chain = [(i, i+1, 1-i%2) for i in range(n-1)]
    chain.extend((i, i+2, 1) for i in range(0,n-2,2))
    y, z, W = dual(n, chain, range(1,n-1,2))
    assert W == tuple(range(0,n-1,2))
    assert len(z) >= 1100 and sum(y)+sum(z.values())==n
    stats["nested in chain"] = len(z)
    print("All checks passed.", dict(stats))


if __name__ == "__main__":
    main()
