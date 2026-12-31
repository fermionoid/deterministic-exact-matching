"""Independent brute comparisons for the implementations in porosity.py."""
from collections import Counter
from itertools import combinations, product
from random import Random

from porosity import Graph, params, scale


def truth(n, edges):
    E = {}
    for i, (a, b, w) in reversed(list(enumerate(edges))):
        if a != b:
            E[(min(a, b), max(a, b), w)] = i

    def rec(mask):
        if mask == 0:
            yield frozenset()
            return
        a = (mask & -mask).bit_length()-1
        for (u, b, _), i in E.items():
            if a == u and mask & (1 << b):
                for T in rec(mask ^ (1 << a) ^ (1 << b)):
                    yield T | {i}

    return list(rec((1 << n)-1))


def checkgraph(n, E, stats, extra=False):
    G = Graph(n, E)
    all_pm = truth(n, E)
    expected = {sum(E[i][2] for i in M) for M in all_pm}
    actual = G.solve()
    assert set(actual) == expected
    for w, A in actual.items():
        assert A in all_pm and sum(E[i][2] for i in A) == w
    stats["graph"] += 1
    stats.update(G.stats)
    if not n or not all_pm:
        return
    if n <= 6 or extra:
        for r in range(min(expected), max(expected)+1):
            A = G.endpoint(G.V, r, min(expected), max(expected))
            assert (A is not None) == (r in expected)
            if A is not None:
                assert A in all_pm and G.w(A) == r
            stats["pin"] += 1
    if not extra:
        return

    def count(M, S):
        return sum((E[i][0] in S) != (E[i][1] in S) for i in M)

    for h in (1, 2, n):
        force = stats["force"] < 22 and h == 2
        stats["force"] += int(force)
        S, data = G.mix(G.V, h, force=force)
        if S is not None:
            mu = max(count(M, S) for M in all_pm)
            assert data == mu and h*mu < len(S) <= n//2
            stats["mix-cut"] += 1
        else:
            assert all(M in all_pm for M in data)
            for k in range(1, n//2+1):
                for subset in combinations(range(n), k):
                    a = sum(count(M, subset) for M in data)
                    assert 2*a >= k
                    stats["shore"] += 1
            stats["mix-expand"] += 1
    for X in all_pm[:3]:
        for k in range(1, min(5, n//2+1)):
            for B in (set(), {0}):
                reached = list(G.near(X, k, B))
                direct = {M for M in all_pm if len(X-M) <= k
                          and not (B & {x for i in X-M for x in E[i][:2]})}
                assert len(reached) == len(direct) and set(reached) == direct
                stats["near"] += 1


def small_center(stats):
    # Exercise the center logic with exact instance-specific radii.
    # 46 independent C4's, target gains 2. Optional gain 1 on one C4.
    for special in (None, 0, 4, 44):
        E = []
        xmin = []
        for j in range(46):
            i = 4*j
            xmin += [len(E), len(E)+1]
            E.extend([(i, i+1, 0), (i+2, i+3, 0),
                      (i, i+2, 1), (i+1, i+3, 1)])
            if j == special:
                E.append((i+1, i+3, 0))
        G = Graph(184, E)
        # Relative to the X obtained below, q-1 C4 moves suffice.
        for r in range(8, 22):
            A = G.center(frozenset(xmin), r, 4, lambda q: 2*(q-1))
            yes = special is not None or r % 2 == 0
            assert (A is not None) == yes
            if yes:
                assert G.w(A) == r and len(A) == 92 and len(G.vertices(A)) == 184
            stats["center-yes" if yes else "center-no"] += 1


if __name__ == "__main__":
    st = Counter()
    rng = Random(22131)
    for n in (0, 1, 2, 3, 4):
        pairs = list(combinations(range(n), 2))
        for states in product(range(4), repeat=len(pairs)):
            E = [(a, b, w) for (a, b), code in zip(pairs, states)
                 for w in (0, 1) if (code >> w) & 1]
            checkgraph(n, E, st)
    for n in (4, 6, 8, 10):
        for j in range(28):
            E = [(a, b, rng.randrange(2)) for a, b in combinations(range(n), 2)
                 if rng.random() < (j+1)/29]
            E += [(a, a+1, rng.randrange(2)) for a in range(0, n, 2)]
            E += [(0, 0, 1)] + E[-2:]
            checkgraph(n, E, st, extra=True)
    small_center(st)
    # Check both sides of the asymptotic threshold using big integers only.
    for bits in (32, 443*10, 443*20, 443*200, 443*400, 443*1000):
        n = 1 << bits
        h = scale(n)
        ell = (n+1).bit_length()
        assert h == max(1, (1 << (bits//443))//ell**2)
        d = 2 + (1 << 20)*h**3*ell**3
        ok, R, radius = params(n, d, h)
        st["big-yes" if ok else "big-no"] += 1
    print(st)
