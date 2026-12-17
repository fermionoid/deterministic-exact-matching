"""Residues of matchings built by adding pairs with at most L occupied runs.

Vertices are 0..n-1, in order of a concatenated spanning path cover.
Each edge has (u, v, integer_cost); its identity is its list index.
A small user-supplied cap gives only witnesses, not a negative certificate.
The paper's theorem supplies sufficient (generally huge) caps.
"""
from random import Random
from functools import lru_cache


def runs(mask):
    return bin(mask & ~(mask << 1)).count("1")


def table(n, edges, q, cap, sides=None, budget=0):
    if q < 1 or n < 0 or cap < 0 or budget < 0:
        raise ValueError("invalid parameter")
    if sides is not None and len(sides) != n:
        raise ValueError("missing sides")
    items = []
    for i, (u, v, w) in enumerate(edges):
        if u == v or min(u, v) < 0 or max(u, v) >= n:
            raise ValueError("expected loopless edge")
        bad = int(sides is not None and sides[u] == sides[v])
        items.append(((1 << u) | (1 << v), w % q, bad, i))
    if n % 2:
        return {}
    current = {(0, 0, 0): ()}
    for _ in range(n // 2):
        new = {}
        for (used, r, b), matching in current.items():
            for pair, cost, extra, index in items:
                if used & pair or b + extra > budget:
                    continue
                nxt = used | pair
                if runs(nxt) <= cap:
                    key = (nxt, (r + cost) % q, b + extra)
                    if key not in new:
                        new[key] = matching + (index,)
        current = new
    return {r: sol for (_, r, _), sol in current.items()}


def reference(n, edges, q, sides, budget):
    # Independent subset recurrence. Vertices can be matched in any order.
    @lru_cache(None)
    def visit(rem, left):
        if not rem:
            return {0}
        first = min(rem)
        out = set()
        for u, v, w in edges:
            if first in (u, v) and u in rem and v in rem:
                extra = int(sides is not None and sides[u] == sides[v])
                if left >= extra:
                    out.update((r+w) % q for r in visit(rem - {u, v}, left-extra))
        return out
    return visit(frozenset(range(n)), budget)


def check(n, edges, q, sides, budget):
    truth = reference(n, edges, q, sides, budget)
    for width in range(1, max(1, n // 2) + 1):
        found = table(n, edges, q, width, sides, budget)
        assert found.keys() <= truth
        for r, sol in found.items():
            assert sorted(v for i in sol for v in edges[i][:2]) == list(range(n))
            assert sum(edges[i][2] for i in sol) % q == r
            if sides is not None:
                assert sum(sides[edges[i][0]] == sides[edges[i][1]] for i in sol) <= budget
            mask = 0
            for i in sol:
                u, v, _ = edges[i]
                mask |= (1 << u) | (1 << v)
                assert runs(mask) <= width
        if found.keys() == truth:
            return width
    raise AssertionError("full table missed a matching")


if __name__ == "__main__":
    rng = Random(900879)
    hist = {}
    for _ in range(500):
        n = rng.randrange(0, 13)
        q = rng.choice([1, 2, 3, 4, 5, 6, 7, 9, 11, 17])
        budget = rng.randrange(3)
        cuts = set(rng.sample(range(1, n), rng.randrange(min(3, n)))) if n else set()
        sides, edges = [], []
        for v in range(n):
            if not v or v in cuts:
                sides.append(rng.randrange(2))
            else:
                sides.append(1 - sides[-1])
                edges.append((v-1, v, rng.randrange(-150, 151)))
        for v in range(n):
            for u in range(v):
                if rng.random() < .38:
                    edges.append((u, v, rng.randrange(-2**80, 2**80)))
        width = check(n, edges, q, sides, budget)
        hist[width] = 1 + hist.get(width, 0)
    print("500 random instances, minimum successful caps:", sorted(hist.items()))
    # All one-path bipartite simple graphs on 8 vertices with mandatory path.
    spine = [(u, u+1, (3*u+1)%5) for u in range(7)]
    pool = [(u, v, (u*v+3*u+7*v)%11) for v in range(8) for u in range(v-1) if (v-u)%2]
    hist = {}
    for mask in range(1 << len(pool)):
        edges = spine + [e for j, e in enumerate(pool) if mask >> j & 1]
        width = check(8, edges, 7, [v % 2 for v in range(8)], 0)
        hist[width] = 1 + hist.get(width, 0)
    print("8 vertices, bipartite, q=7, minimum successful caps:", sorted(hist.items()))
