"""Independent direct cost tables and geometry tests for marked_host."""
from collections import Counter
from itertools import combinations
from random import Random

from marked_host import host
from verify_red_chain import bicritical, ladder, reference


def check(n, edges, F, bad, stats):
    V = frozenset(range(n))
    data = {}
    assert bicritical(n, edges)
    got = host(n, edges, F, bad, data)
    expected = reference(n, edges)(V)
    assert set(got) == set(expected), (n, edges, F, bad, set(got), set(expected))
    for cost, ids in got.items():
        assert all(0 <= i < len(edges) for i in ids)
        assert sorted(v for i in ids for v in edges[i][:2]) == list(range(n))
        assert sum(edges[i][2] for i in ids) == cost
    marks = [(u, v, int(i in F)) for i, (u, v, _) in enumerate(edges)]
    a = max(reference(n, marks)(V))
    d = data["holes"] // 2
    assert data["max cover"] <= data["cover bound"] <= len(bad) + 2*a + d*(8*a+2)
    stats["cases"] += 1
    stats["witnesses"] += len(got)
    stats["cuts"] += data["cuts"]
    stats["multiple chains"] += int(data["active chains"] > 1)
    stats["free marks"] += int(any(not edges[i][2] for i in F))
    stats["cost above one"] += int(any(c > 1 for u, v, c in edges if u != v))
    stats["no marks"] += int(not F)
    stats["bad only"] += int(not F and bool(bad))
    stats["overlap"] += int(any(bad.intersection(edges[i][:2]) for i in F))


def random_wheel(n, rng, stats):
    links = [(v, (v + 1) % (n - 1)) for v in range(n - 1)]
    links.extend((v, n - 1) for v in range(n - 1))
    links.extend((u, v) for u, v in combinations(range(n), 2) if not rng.randrange(4))
    links.extend([(1, 0), (0, 1), (1, 1)])
    rng.shuffle(links)
    bad = set(rng.sample(range(n), rng.randrange(n + 1)))
    F, ends = set(), set()
    for e, (u, v) in enumerate(links):
        if u != v and ends.isdisjoint((u, v)) and not rng.randrange(5):
            F.add(e)
            ends.update((u, v))
    cover = ends | bad
    edges = [(u, v, 0 if cover.isdisjoint((u, v)) else rng.choice((0, 0, 1, 2, 5, 11)))
             for u, v in links]
    check(n, edges, F, bad, stats)


def chains(m, t, stats):
    n, edges, _ = ladder(m)
    if t:
        p, other, _ = ladder(t)
        edges.extend((a+n, b+n, c) for a, b, c in other)
        edges.extend((u, v+n, 0) for u in (3, 4) for v in (3, 4))
        n += p
    F = {i for i, (_, _, marked) in enumerate(edges) if marked}
    # The marks drive the chains even though they cost nothing. Weighted
    # parallel copies test both the mark identity and the original edge IDs.
    extra = [(edges[i][1], edges[i][0], 3 + i % 7) for i in sorted(F)]
    edges = [(u, v, 0) for u, v, c in edges]
    edges.extend(extra)
    edges.extend([(1, 2, 17), (2, 1, 19)])
    check(n, edges, F, {1}, stats)


def main():
    rng, stats = Random(10257), Counter()
    for n in (4, 6, 8, 10, 12):
        for _ in range(60):
            random_wheel(n, rng, stats)
    for m in range(1, 10):
        chains(m, 0, stats)
    for m, t in ((5, 6), (6, 7), (7, 7)):
        chains(m, t, stats)
    edges = [(u, v, 0) for u, v in combinations(range(4), 2)]
    check(4, edges + [(0, 1, 2**120), (1, 0, 3), (3, 3, 9)], {0}, set(), stats)
    check(4, edges, set(), set(), stats)
    for F in ({0, 1}, {6}, set()):
        try:
            host(4, [(u, v, int(i == 0)) for i, (u, v, c) in enumerate(edges)],
                 F, set())
        except ValueError:
            continue
        raise AssertionError("invalid cover accepted")
    assert all(stats[k] for k in ("multiple chains", "overlap", "bad only", "free marks"))
    print(stats)


if __name__ == "__main__":
    main()
