"""Independent enumeration and small-parameter stress for hamming_chain.py."""
from collections import Counter
from itertools import combinations
from random import Random
from math import gcd

from hamming_chain import Chain
from check_porosity import truth


def one_cycle(G, diff):
    a = set(G.E[min(diff)][:2])
    while True:
        z = set(a)
        for e in diff:
            x, y, _ = G.E[e]
            if x in a or y in a:
                z.update((x, y))
        if z == a:
            return z == G.vertices(diff)
        a = z


def case(n, E, stats, attempts):
    G = Chain(n, E)
    all_pm = truth(n, E)
    weights = {G.w(M) for M in all_pm}
    for X in all_pm[:3]:
        diffs = {X ^ Y for Y in all_pm if X != Y and len(X-Y) <= 3
                 and one_cycle(G, X ^ Y)}
        actual = list(G.circles(X, 3))
        assert diffs == {d for _, _, d in actual}
        assert len(diffs) == len(actual)
        for h, T, d in actual:
            assert T == d & X and X ^ d in all_pm
            assert h == G.w(X ^ d)-G.w(X)
        stats["decomposition"] += 1

    for r in attempts:
        for D in (1, 7, 16):
            A = G.decide(r, 3, 0.25, probe=(D, 1, 1))
            stats[A[0]] += 1
            if A[0] == "YES":
                assert A[1] in all_pm and G.w(A[1]) == r
            elif A[0] == "NO":
                assert r not in weights
            elif A[0] == "MOD":
                _, X, q, Z = A
                assert X in all_pm and 2 <= q <= 4
                assert 4*max(len(Z), abs(G.w(X)-r)) <= n
                for Y in all_pm:
                    if len(X-Y) <= 3 and G.vertices(X-Y).isdisjoint(Z):
                        assert (G.w(Y)-G.w(X)) % q == 0
            else:
                assert A == ("UNKNOWN",)
    stats.update(G.stats)


def opposing(rs, ss, stats):
    # Realize every signed coin by a simple alternating even cycle.
    E = []
    X = set()
    rows = [{}, {}]
    n = 0
    for t, gains in enumerate((rs, ss)):
        for gain in gains:
            k = abs(gain)
            row = rows[t][gain] = []
            for _ in range(40):
                old, new = set(), set()
                for i in range(0, 2*k, 2):
                    old.add(len(E))
                    E.append((n+i, n+i+1, int(gain < 0)))
                    new.add(len(E))
                    E.append((n+i+1, n+(i+2) % (2*k), int(gain > 0)))
                X.update(old)
                row.append((frozenset(old), frozenset(old | new)))
                n += 2*k
    G = Chain(n, E)
    whole = G.combine(*rows)
    X = frozenset(X)
    p = max(abs(x) for x in rs+ss)
    for d in range(-p*(p-1), p*(p-1)+1):
        A = G.fill(X, whole, G.w(X)+d)
        assert A is not None and G.w(A) == G.w(X)+d
        stats["opposite"] += 1


if __name__ == "__main__":
    st = Counter()
    rng = Random(33744)
    for n in (4, 6, 8, 10, 12):
        for j in range(48):
            E = [(i, i+1, rng.randrange(2)) for i in range(0, n, 2)]
            E += [(a, b, rng.randrange(2)) for a, b in combinations(range(n), 2)
                  if rng.random() < (0.1+0.4*rng.random())]
            case(n, E, st, range(n//2+1))
    for k in range(3, 9):
        # Two rigid cycles, each has only all-red or all-blue PM.
        n = 4*k
        E = [(j+i, j+(i+1) % (2*k), i % 2)
             for j in (0, 2*k) for i in range(2*k)]
        case(n, E, st, range(n//2+1))
    for t in (1, 2, 3, 4, 5):
        for u in (1, 2, 3, 4, 5):
            gains = lambda k: (1,) if k == 1 else (k-1, k)
            opposing(gains(t), tuple(-j for j in gains(u)), st)
    print(st)
