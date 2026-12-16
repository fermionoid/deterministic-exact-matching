"""Finite tests for exact-matching searches with two vacancies."""
from collections import Counter
from functools import lru_cache
from random import Random
from vacancies import key, explore


def sample(family, i):
    name, n, density, scale = family.split("_")
    n, d, s = map(int, (n, density, scale))
    gen = Random(i + 9657291)
    bip = name in ("bip", "bare", "band", "regular", "split")
    mates = [(2 * j, 2 * j + 1) for j in range(n // 2)]
    others = []
    if name == "regular" or name == "cubic":
        for _ in range(d):
            if bip:
                idx = list(range(n // 2))
                gen.shuffle(idx)
                pairs = [(2 * j, 2 * idx[j] + 1) for j in range(n // 2)]
            else:
                ordering = gen.sample(range(n), n)
                pairs = [(x, y) for x, y in zip(ordering[::2], ordering[1::2])]
            others += pairs
    elif name == "ring":
        # A union of squares and a few links, including non-bipartite links.
        other = [j for j in range(n // 2)]
        gen.shuffle(other)
        while len(other) >= 2:
            a, b = other.pop(), other.pop()
            p = gen.randrange(2)
            others += [(2 * a, 2 * b + p), (2 * a + 1, 2 * b + 1 - p)]
        others.extend(tuple(gen.sample(range(n), 2)) for _ in range(d))
    else:
        for u in range(n):
            for v in range(u + 1, n):
                if (u, v) in mates or (bip and ((u ^ v) & 1) == 0):
                    continue
                if name == "band" and abs(u - v) > 7:
                    continue
                if name == "split" and u // 6 != v // 6 and gen.randrange(5):
                    continue
                if gen.randrange(100) < d:
                    others.append((u, v))
    order = list(range(len(mates) + len(others)))
    gen.shuffle(order)
    all_edges = mates + others
    E = []
    initial = 0
    for j, a in enumerate(order):
        u, v = all_edges[a]
        w = gen.randrange(s)
        if name == "bare" and a < len(mates):
            w = 0
        E.append((u, v, w))
        if a < len(mates):
            initial |= 1 << j
    return n, E, initial


def oracle(n, E):
    by_vertex = [[] for _ in range(n)]
    for i, (u, v, w) in enumerate(E):
        by_vertex[u].append((v, i, w))
        by_vertex[v].append((u, i, w))

    @lru_cache(None)
    def recurse(mask):
        if not mask:
            return {0: 0}
        u = (mask & -mask).bit_length() - 1
        part = mask ^ (1 << u)
        out = {}
        for v, i, w in by_vertex[u]:
            if part >> v & 1:
                for k, x in recurse(part ^ (1 << v)).items():
                    out.setdefault(k + w, x | (1 << i))
        return out

    return recurse


def run(family, start, stop):
    cmd, family = family.split("-", 1)
    kinds, degs = cmd.split(":")
    cnt = Counter()
    ex = {}
    for i in range(start, stop):
        n, E, base = sample(family, i)
        ref = oracle(n, E)
        full = (1 << n) - 1
        truth = ref(full)
        cnt["cases"] += 1
        cnt["totals"] += len(truth)
        for j, d in enumerate(map(int, degs)):
            mono = kinds[j] == "m"
            test = kinds[j] == "a"
            hit, table, kept = explore(n, E, base, d, mono=mono)
            name = kinds[j] + str(d) + "_"
            cnt[name + "tested"] += 1
            cnt[name + "vectors"] += sum(map(len, table.values()))
            cnt[name + "peak"] = max(cnt[name + "peak"], max(map(len, table.values())))
            for t, x in hit.items():
                assert key(n, E, x) == (0, t) and t in truth
            bad = sorted(set(truth) - set(hit))
            if bad:
                cnt[name + "missed_graphs"] += 1
                cnt[name + "missed"] += len(bad)
                ex.setdefault(name, [i, bad[:10]])
            if test:
                for a in range(n):
                    for b in range(a):
                        D = (1 << a) | (1 << b)
                        expect = ref(D ^ full)
                        cnt[name + "pairs"] += len(expect)
                        for t in expect:
                            if not table.get((D, t)):
                                cnt[name + "absent"] += 1
                                ex.setdefault(name + "absent", [i, a, b, t])
            if not bad:
                break
        ref.cache_clear()
    return dict(cnt), ex
COMPARISONS = (
    ("general_12_32_2", 3600),
    ("bip_14_43_2", 3600),
    ("bare_14_50_2", 1800),
    ("band_20_60_2", 900),
    ("ring_20_14_2", 1800),
    ("cubic_18_2_2", 1800),
    ("regular_18_2_2", 1800),
    ("ring_18_10_15", 1000),
    ("general_10_46_8", 3000),
    ("bip_12_65_8", 2000),
)


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser()
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    accumulated = Counter()
    for name, size in COMPARISONS:
        counts, examples = run("f:0-" + name, 0, size if args.full else 5)
        print(name, counts["cases"], counts["totals"], examples)
        accumulated.update(counts)
    print("cases and totals:", accumulated["cases"], accumulated["totals"])
    if args.full:
        assert accumulated["cases"] == 21300
        assert accumulated["totals"] == 183039
        assert not accumulated["f0_missed"]
