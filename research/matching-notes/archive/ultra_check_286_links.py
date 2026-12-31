"""Independent integer checks of partial_links. No symbolic substitutions."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from random import Random


def bits(a):
    while a:
        b = a & -a
        yield b
        a ^= b


def subs(a):
    b = a
    while True:
        yield b
        if not b:
            break
        b = (b-1) & a


def test(n, extra, count):
    # Position j has vertices 2j,2j+1. Every list entry is one physical edge.
    allpos = (1 << n) - 1
    point = [1 << (i//2) for i in range(2*n)]
    vertices = [sum(3 << (2*i) for i in range(n) if a >> i & 1)
                for a in range(1 << n)]
    adj = {1 << i: 0 for i in range(2*n)}
    inc = [[] for _ in range(2*n)]
    edges = [(2*i, 2*i+1) for i in range(n)] + extra
    for e, (i, j) in enumerate(edges):
        adj[1 << i] |= 1 << j
        adj[1 << j] |= 1 << i
        inc[i].append((e, 1 << j))
        inc[j].append((e, 1 << i))

    @lru_cache(None)
    def rank(rows, cols):
        # If i occurs only on the row side, each incident variable in this
        # submatrix occurs only in that row. Expand arbitrary minors there.
        # For equal sets a maximum matching gives the generic skew rank.
        if not rows or not cols:
            return 0
        if rows == cols:
            i = rows & -rows
            return max([rank(rows ^ i, rows ^ i)] +
                       [2 + rank(rows ^ i ^ j, rows ^ i ^ j)
                        for j in bits(adj[i] & rows)])
        diff = rows & ~cols
        if not diff:
            return rank(cols, rows)
        i = diff & -diff
        return max([rank(rows ^ i, cols)] +
                   [1 + rank(rows ^ i, cols ^ j) for j in bits(adj[i] & cols)])

    def cross(a, b):
        # Direct complementary minor identity for K^{-1}:
        # rk K^{-1}[A,B] = rk K[V-B,V-A] - (|V|-|A|-|B|).
        v = vertices[allpos]
        return (rank(v ^ vertices[b], v ^ vertices[a])
                - vertices[allpos ^ (a | b)].bit_count())

    cycles = set()

    def pm(v, chosen):
        if v:
            i = (v & -v).bit_length()-1
            for e, j in inc[i]:
                if j & v:
                    pm(v ^ (1 << i) ^ j, chosen + [e])
            return
        count['matchings'] += 1
        parts = []
        for e in chosen:
            if e < n:
                continue
            i, j = edges[e]
            c = point[i] | point[j]
            rest = []
            for part in parts:
                if part & c:
                    c |= part
                else:
                    rest.append(part)
            parts = rest + [c]
        cycles.update(parts)

    pm(vertices[allpos], [])
    count['graphs'] += 1
    comp = {}
    size_order = sorted(range(1 << n), key=int.bit_count)
    for alive in size_order:
        parts = list(bits(alive))
        for c in cycles:
            if c & ~alive:
                continue
            rest = []
            for p in parts:
                if p & c:
                    c |= p
                else:
                    rest.append(p)
            parts = rest + [c]
        comp[allpos ^ alive] = parts
    for a in range(1, 1 << n):
        for b in subs(allpos ^ a):
            if not b:
                continue
            r = cross(a, b)
            sep = next(p.bit_count() for p in size_order if
                       not any(q & a and q & b for q in comp[p]))
            count['cross'] += 1
            assert sep <= r, (edges, a, b, sep, r)
            if a.bit_count() == 1:
                assert r > 1 or not sep, (edges, a, b, r, sep)
                if b.bit_count() == 1:
                    assert (r == 2) == (sep == 1)
                if not sep and r == 2:
                    count['failed_converse'] += 1

    for s in range(1 << n):
        nu = {}
        tau = {}
        for alive in size_order:
            cset = [c for c in cycles if c & s and not (c & ~alive)]
            nu[alive] = max([0] + [1+nu[alive ^ c] for c in cset])
            tau[alive] = next(p.bit_count() for p in size_order if
                              not (p & ~alive) and all(p & c for c in cset))
        if not nu[allpos]:
            continue
        k = 1 + nu[allpos]
        t = max(tau[w] for w in size_order if nu[w] < k-1)
        fixed = [w for w in size_order if w.bit_count() == tau[allpos]
                 and tau[allpos ^ w] == 0]
        for p in size_order:
            if tau[allpos] <= p.bit_count() + (k-1)*t:
                break
            large = [q for q in comp[p] if nu[q] == k-1]
            assert len(large) == 1, (edges, s, p, k, t)
            for T in fixed:
                count['concentration'] += 1
                count['nonempty_fix'] += bool(p)
                assert (T & ~large[0]).bit_count() <= p.bit_count()
    rank.cache_clear()


if __name__ == '__main__':
    pairs = list(combinations(range(6), 2))
    assert len(pairs) == 15
    totals = Counter()
    for mask in range(1 << 15):
        test(3, [e for j, e in enumerate(pairs) if mask >> j & 1], totals)
    print("exhaustive", dict(totals), flush=True)
    rng = Random(286)
    totals = Counter()
    for n in [4, 5]:
        pairs = list(combinations(range(2*n), 2))
        for _ in range(200):
            test(n, rng.choices(pairs, k=rng.randint(1, 5*n)), totals)
    print("multigraph sample", dict(totals))
