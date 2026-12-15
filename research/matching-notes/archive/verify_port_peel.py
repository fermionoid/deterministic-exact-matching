"""Independent, enumerative check of the fixed-root two-hole recursion.

Instead of LP and a bounded-span solver we enumerate all barriers and small
spectra. Returned witnesses use input edge ids, also after many contractions.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from random import Random
from verify_neutral_arm import subsets


def oracle(V, E):
    adj = {u: [] for u in V}
    for i, (u, v, w) in enumerate(E):
        adj[u].append((v, i, w))
        adj[v].append((u, i, w))

    @lru_cache(None)
    def solve(U):
        if not U:
            return {0: ()}
        u = min(U)
        ans = {}
        for v, i, w in adj[u]:
            if v in U:
                for p, M in solve(U-{u, v}).items():
                    ans[p+w] = M+(i,)
        return ans
    return solve


def diameter(S):
    return max(S)-min(S) if S else 0


def barriers(V, E):
    adj = {u: set() for u in V}
    for u, v, _ in E:
        adj[u].add(v)
        adj[v].add(u)
    table = {}
    for P in subsets(V):
        if len(P) < 2 or len(P) > (len(V)-2)//2:
            continue
        even, odd = [], []
        U = set(V-P)
        while U:
            seq = [U.pop()]
            for v in seq:
                for u in sorted(adj[v] & U):
                    U.remove(u)
                    seq.append(u)
            (odd if len(seq)%2 else even).append(frozenset(seq))
        if len(odd)+2 != len(P):
            continue
        for A in even:
            R = frozenset().union(*(adj[u] for u in A))-A
            assert len(R) >= 2
            for B in even:
                if A == B:
                    continue
                for x in A:
                    for y in B:
                        table.setdefault((x, y), []).append((A, P, R))
    return table


def peel(V, E, y, stats, depth=0):
    stats["depth"] = max(stats["depth"], depth)
    solve = oracle(V, E)
    K = diameter(solve(V))
    for x, z in combinations(V, 2):
        assert solve(V-{x, z})
    tab = barriers(V, E)
    candidates = set(abc for (x, t), L in tab.items() if t == y for abc in L)
    if not candidates:
        out = {x: solve(V-{x, y}) for x in V-{y}}
        assert all(diameter(S) <= 3*K for S in out.values())
        return out

    def key(abc):
        A, P, R = abc
        return (len(A), sorted(A), sorted(P))
    A, P, R = max(candidates, key=key)
    while True:
        bad = next(((x, r) for x in sorted(A) for r in sorted(R) if (x, r) in tab), None)
        if bad is None:
            break
        x, r = bad
        possible = [abc for abc in tab[x, y] if abc[0] < A]
        assert possible
        A, P, R = max(possible, key=key)
        stats["strict shrink"] += 1

    # Every x in A and every actual external contact r has a channel.
    for x in A:
        for r in R:
            assert diameter(solve(V-{x, r})) <= 3*K
            stats["channel checks"] += 1
    stats["peels"] += 1
    F = V-A
    closed = solve(A)
    assert diameter(closed) <= K and closed
    if len(closed) > 1:
        stats["variable closure"] += 1
    hit = {p: [] for p in R}
    keep = []
    for i, (u, v, w) in enumerate(E):
        if u in F and v in F:
            keep.append(i)
        elif (u in A) != (v in A):
            if u not in A:
                u, v = v, u
            hit[v].append((u, i, w))

    single, double = {}, {}
    for x in A:
        for p in R:
            row = single[x, p] = {}
            for u, i, w in hit[p]:
                if u != x:
                    for c, M in solve(A-{x, u}).items():
                        row[w+c] = M+(i,)
            assert diameter(row) <= 3*K
            stats["single spectra"] += 1
    for p, q in combinations(sorted(R), 2):
        row = double[p, q] = {}
        for u, i, w in hit[p]:
            for v, j, z in hit[q]:
                if u != v:
                    for c, M in solve(A-{u, v}).items():
                        row[w+z+c] = M+(i, j)
        assert diameter(row) <= K
    out = {x: {} for x in V-{y}}
    for b, closed_M in closed.items():
        edges = [E[i] for i in keep]
        expand = [(i,) for i in keep]
        for (p, q), row in double.items():
            for c, M in row.items():
                edges.append((p, q, c-b))
                expand.append(M)
        child_solve = oracle(F, edges)
        assert diameter(child_solve(F)) <= K
        child = peel(F, edges, y, stats, depth+1)
        for z, row in child.items():
            for c, M in row.items():
                k = sum(i >= len(keep) for i in M)
                assert k <= 1 and (k == 0 or z not in P)
                proj = tuple(j for i in M for j in expand[i])
                out[z][b+c] = proj if k else proj + closed_M
                if z in R:
                    for x in A:
                        for a, N in single[x, z].items():
                            out[x][a+c] = proj+N
    for x, row in out.items():
        assert set(row) == set(solve(V-{x, y}))
        for c, M in row.items():
            assert sorted(v for e in M for v in E[e][:2]) == sorted(V-{x, y})
            assert sum(E[e][2] for e in M) == c
            stats["decoded prices"] += 1
    return out


def chain(size, rng, extra=True):
    # Two universal vertices, with even arms or a path of pairs.
    m = 2*size
    V = frozenset(range(m+2))
    prices = [rng.randrange(-10**45, 10**45) for i in V]
    E = []
    def put(i, j, w):
        E.append((i, j, w+prices[i]+prices[j]))
    put(m, m+1, 0)
    for i in range(size):
        put(2*i, 2*i+1, 0)
        if extra and i % 2:
            put(2*i, 2*i+1, 2)
        for a in (2*i, 2*i+1):
            put(m, a, i)
            put(m+1, a, -i)
        if i and rng.random() < .36:
            put(2*i-2, 2*i, 0)
    return V, E


def main():
    stats = Counter()
    rng = Random(20261213)
    for n in (4, 6, 8, 10):
        for trial in range(60):
            V = frozenset(range(n))
            E = [(i, j, rng.randrange(-10, 11))
                 for i, j in combinations(V, 2) if rng.random() < .52]
            solve = oracle(V, E)
            if all(solve(V-{i, j}) for i, j in combinations(V, 2)):
                peel(V, E, rng.randrange(n), stats)
                stats["ordinary"] += 1
    for i in range(35):
        V, E = chain(3+i%3, rng, i%3 != 0)
        peel(V, E, 0, stats)
        stats["universal"] += 1
    # Two positive sets sharing one pole, with a succession of barriers.
    for i in range(30):
        n = 8+2*(i%3)
        V = frozenset(range(n))
        E = [(0, j, rng.randrange(-3, 4)) for j in range(1, n)]
        for j in range(1, n-1):
            E.append((j, j+1, rng.randrange(-4, 5)))
        E.append((1, n-1, 4))
        # A wheel; adding a chord or a connected pair with 2 shared
        # universal contacts creates nontrivial 2-barriers.
        V = V | {n, n+1}
        E.extend([(n, n+1, 0), (0, n, 2), (0, n+1, -2), (1, n, -1), (1, n+1, 1)])
        peel(V, E, n, stats)
        stats["wheels"] += 1
    for k in range(4, 8):
        V = frozenset(range(2*k))
        E = [(u, v, rng.randrange(-3, 4))
             for u, v in combinations(V, 2) if v//2-u//2 <= 1]
        peel(V, E, 2*k-1, stats)
        stats["clique chains"] += 1
    assert stats["strict shrink"]
    print(dict(stats), flush=True)


if __name__ == "__main__":
    main()
