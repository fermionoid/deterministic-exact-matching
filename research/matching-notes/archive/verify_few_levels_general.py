"""Independent spectrum and odd cycle transversal checks."""
from collections import Counter
from itertools import combinations
from random import Random

from few_levels_general import spectrum, transversal
from verify_three_levels import family, enumerate_pm


def check_oct(n, E, counts):
    adj = [set() for _ in range(n)]
    for i, j, c in E:
        if i != j:
            adj[i].add(j)
            adj[j].add(i)
    Z = transversal(adj)
    def valid(T):
        return any(all(i in T or j in T or ((mask >> i) ^ (mask >> j)) & 1
                       for i, j, _ in E if i != j) for mask in range(1 << n))
    assert valid(Z)
    if Z:
        assert not any(valid(U) for U in combinations(range(n), len(Z)-1))
    counts["oct"] += 1


def check(n, E, counts):
    if n <= 7:
        check_oct(n, E, counts)
    stats = {}
    got = spectrum(n, E, stats)
    clean = [(i, j, w) for i, j, w in E if i != j]
    if n and (not clean or max(max(i, j) for i, j, w in clean) < n-1):
        truth = []
    elif n == 0:
        truth = [0]
    else:
        truth = [w for M, w in enumerate_pm(clean)]
    assert set(got) == set(truth), (n, E, got, truth)
    for w, M in got.items():
        assert sum(E[e][2] for e in M) == w
        assert sorted(v for e in M for v in E[e][:2]) == list(range(n))
    counts["graphs"] += 1
    counts["pm"] += len(truth)
    counts["witnesses"] += len(got)
    counts["cut_graphs"] += stats["cuts"] > 0
    counts["cuts"] += stats["cuts"]
    counts["max_oct"] = max(counts["max_oct"], stats["t"])
    counts["orientations"] += stats["orientations"]


if __name__ == "__main__":
    counts = Counter()
    rng = Random(20261213)
    B = 10**75+37
    for n in (0, 1, 2, 3, 4, 5):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            E = [(u, v, rng.choice([-B, 1, 0, B**2]))
                 for i, (u, v) in enumerate(pairs) if mask & (1 << i)]
            check(n, E, counts)
    for n in (6, 7, 8, 10):
        for trial in range(85):
            pi = [rng.randrange(-B, B) for i in range(n)]
            pairs = list(combinations(range(n), 2))
            E = [(u, v, pi[u]+pi[v]+rng.choice([-B, 1, 0, B**2]))
                 for u, v in pairs if rng.random() < 0.32 or (u % 2 == 0 and v == u+1)]
            E.extend([(0, 0, 7), (0, 1, pi[0]+pi[1]+2)])
            check(n, E, counts)
    print("ordinary", dict(counts), flush=True)
    counts = Counter()
    for k in range(4, 8):
        for form in ("core", "brick", "red"):
            E, _ = family(k, form)
            n = 1+max(max(u, v) for u, v, w in E)
            check(n, E, counts)
    print("three-level", dict(counts))
