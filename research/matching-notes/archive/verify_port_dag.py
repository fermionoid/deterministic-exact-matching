"""Compare the direct port DAG with exhaustive matching on small graphs."""
from collections import Counter
from itertools import combinations
from random import Random

from port_dag import reference_dag
from verify_port_peel import chain, diameter, oracle


def check(V, edges, y, stats):
    E = [(a, b, w) for a, b, w in edges if a != b]
    truth = oracle(V, E)
    span = diameter(truth(V))
    local = Counter()
    rows = reference_dag(V, edges, y, local)
    assert set(rows) == V-{y}
    assert local["max bounded span"] <= 3*span
    stats["instances"] += 1
    for name, count in local.items():
        if name == "depth":
            stats[name] = max(stats[name], count)
        elif name != "max bounded span":
            stats[name] += count
    stats["zero span"] += span == 0
    stats["nontrivial DAG"] += bool(local["chosen arcs"])
    stats["extra arc instances"] += local["chosen arcs"] < local["all arcs"]

    for limit in (None, 1 + stats["instances"] % 5):
        got = rows if limit is None else reference_dag(V, edges, y, limit=limit)
        assert set(got) == V-{y}
        for x, row in got.items():
            U = V-{x, y}
            expected = truth(U)
            assert set(row) <= set(expected)
            if limit is None:
                assert set(row) == set(expected)
                stats["two-hole tables"] += 1
                stats["large two-hole span"] += diameter(row) > 3*span
            else:
                assert len(row) == min(limit, len(expected))
                stats["saturated tables"] += len(row) < len(expected)
            for cost, matching in row.items():
                assert all(0 <= j < len(edges) for j in matching)
                assert sorted(t for j in matching for t in edges[j][:2]) == sorted(U)
                assert sum(edges[j][2] for j in matching) == cost
                stats["full witnesses" if limit is None else "capped witnesses"] += 1
    return rows


def clique_chain(k):
    # Closed chains have cost 0. Opposite holes give exponentially many costs.
    V = frozenset(range(2*k))
    E = [(2*i, 2*i+1, 0) for i in range(k)]
    for i in range(1, k):
        for u in (2*i-2, 2*i-1):
            E.extend(((u, 2*i, 2**i), (u, 2*i+1, -2**i)))
    return V, E


def main():
    stats = Counter()
    rng = Random(20261214)
    for n in (4, 6, 8, 10, 12):
        V = frozenset(range(n))
        for _ in range(48):
            edges = [(u, v, rng.randrange(-15, 16))
                     for u, v in combinations(V, 2) if rng.random() < .54]
            feasible = oracle(V, [(u, v, 0) for u, v, _ in edges])
            if not all(feasible(V-{i, j}) for i, j in combinations(V, 2)):
                continue
            edges.insert(0, (0, 0, -1000))
            u, v, w = rng.choice(edges[1:])
            edges.extend(((v, u, w), (u, v, w-3)))
            check(V, edges, rng.randrange(n), stats)
            stats["random"] += 1
    for k in range(3, 7):
        for i in range(10):
            V, edges = chain(k, rng, extra=(i % 3 != 0))
            check(V, edges, i % len(V), stats)
            stats["universal poles"] += 1

    # Three or four poles, some singleton odd groups, and several even
    # groups. All vertices in a group see every pole.
    for poles in (3, 4):
        for sizes in ((2, 2), (2, 4), (2, 2, 2)):
            labels = list(range(poles))
            parts = [[j] for j in range(poles, 2*poles-2)]
            n = 2*poles-2
            for length in sizes:
                parts.append(list(range(n, n+length)))
                n += length
            V = frozenset(range(n))
            pairs = list(combinations(labels, 2))
            for part in parts:
                pairs.extend(combinations(part, 2))
                pairs.extend((u, v) for u in part for v in labels)
            E = [(u, v, rng.randrange(-8, 9)) for u, v in pairs]
            for y in (0, n-1):
                check(V, E, y, stats)
                stats["odd groups"] += 1

    for k in range(3, 9):
        V, edges = clique_chain(k)
        rows = check(V, edges, 2*k-1, stats)
        assert len(rows[0]) == 2**(k-2)
        stats["clique chains"] += 1
    # Repeated attachment to arbitrary pairs preserves bicriticality.
    # Some minimal shores have several usable components when closed.
    for i in range(32):
        n = 8 + 2*(i % 3)
        V = frozenset(range(n))
        pairs = list(combinations(range(4), 2))
        for j in range(4, n, 2):
            a, b = rng.sample(range(j), 2)
            pairs.extend(((j, j+1), (a, j), (b, j), (a, j+1), (b, j+1)))
        E = [(u, v, rng.randrange(-50, 51)) for u, v in pairs]
        check(V, E, n-1, stats)
        stats["pair attachments"] += 1
    for name in ("discarded variable", "merged factors", "saturated tables",
                 "large two-hole span", "extra arc instances",
                 "split openings", "split closures"):
        assert stats[name] > 0
    assert stats["depth"] >= 3
    print(dict(stats))


if __name__ == "__main__":
    main()
