"""Enumeration checks for the small-price-label algorithm of section 115."""
from collections import Counter
from itertools import product
from random import Random
from few_levels_bip import spectrum


def oracle(n, edges):
    nbr = [[] for _ in range(n)]
    for e, (i, j, w) in enumerate(edges):
        nbr[i].append((j, w))
    def go(i, used, t):
        if i == n:
            yield t
            return
        for j, w in nbr[i]:
            if j not in used:
                yield from go(i+1, used | {j}, t+w)
    return Counter(go(0, set(), 0))


def test(n, E, total, force=False):
    stats = Counter()
    got = spectrum(n, E, stats, force_layers=force)
    expected = oracle(n, E)
    assert set(got) == set(expected), (n, E, got, expected)
    for t, M in got.items():
        assert sorted(E[e][1] for e in M) == list(range(n))
        assert [E[e][0] for e in M] == list(range(n))
        assert sum(E[e][2] for e in M) == t
    total["graphs"] += 1
    total["PMs"] += sum(expected.values())
    total["witnesses"] += len(got)
    total["layer_calls"] += stats["span_calls"]-stats["subset_calls"]
    total["subset_calls"] += stats["subset_calls"]
    total["restarts"] += stats["restarts"]
    total["restarted_graphs"] += bool(stats["restarts"])
    total["multi_column"] += stats["max_columns"] >= 3
    total["max_height"] = max(total["max_height"], stats["height"])


def main():
    rng = Random(20261213)
    total = Counter()
    B = (1 << 137)+45
    for n in range(4):
        for delta in product((None, -1, B), repeat=n*n):
            E = [(i//n, i%n, w) for i, w in enumerate(delta) if w is not None]
            test(n, E, total, force=True)
    print("exhaustive", dict(total), flush=True)
    rnd = Counter()
    for n in range(1, 6):
        for rep in range(60):
            L = [rng.randrange(-B, B) for _ in range(n)]
            R = [rng.randrange(-B, B) for _ in range(n)]
            E = [(i, j, L[i]+R[j]+rng.choice((0, 1, -2, B, B*B)))
                 for i in range(n) for j in range(n)
                 if i == j or rng.random() < .4]
            if rep % 2 == 0:
                i, j, cost = rng.choice(E)
                E.append((i, j, cost+rng.choice((0, 1, B))))
            test(n, E, rnd)
    print("random", dict(rnd), flush=True)
    special = Counter()
    for n in range(3, 9):
        # Only the first row varies, so labels of height 1 suffice.
        E = [(i, j, int(i == 0)*[1, B, B*B, B**3][j % 4])
             for i in range(n) for j in range(n)]
        test(n, E, special, force=True)
    print("special", dict(special))


if __name__ == "__main__":
    main()
