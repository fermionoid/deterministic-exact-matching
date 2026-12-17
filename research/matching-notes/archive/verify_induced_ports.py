"""Independent exhaustive checks for the §118 induced-subgraph reduction.

Run with python3 -B verify_induced_ports.py. Only the test code enumerates
structural histograms. It checks every projection before the next lift.
"""
from collections import Counter
from itertools import combinations
from random import Random

from induced_ports import induced_peel
from verify_port_peel import chain, diameter, oracle


def check(V, E, y, counts):
    V = frozenset(V)
    truth = oracle(V, E)
    K = diameter(truth(V))
    assert all(truth(V-{u, v}) for u, v in combinations(V, 2))
    cache = {}

    def scalar(U):
        assert U < V and len(V-U) >= 2
        table = truth(U)
        assert table and diameter(table) <= 3*K
        for w, M in table.items():
            assert sorted(v for i in M for v in E[i][:2]) == sorted(U)
            assert sum(E[i][2] for i in M) == w
        counts["checked scalar"] += 1
        return table

    def audit(kind, H, U, table, types, omit):
        # Rebuild the permitted edge set and all structural PMs from scratch.
        # Do not call the optimizer, the inverse recursion or the bag routines.
        skip = frozenset(omit or ())
        key = H, U, skip, kind == "local"
        if key not in cache:
            adj = {v: [] for v in U}
            for e, (a, b, _, _) in H.edges.items():
                if a in U and b in U and {a, b} != skip:
                    adj[a].append((b, e))
                    adj[b].append((a, e))

            def match(S):
                if not S:
                    yield ()
                    return
                u = min(S)
                for v, e in adj[u]:
                    if v in S:
                        for M in match(S-{u, v}):
                            yield (e,)+M

            labels = {}
            for M in match(U):
                c = 0 if kind == "local" else H.c
                m = Counter() if kind == "local" else H.m.copy()
                for e in M:
                    c += H.edges[e][2]
                    m.update(H.edges[e][3])
                labels[frozenset(M)] = (c, m)
            assert labels
            keys = {k for _, m in labels.values() for k in m}
            base = {k: min(m[k] for _, m in labels.values()) for k in keys}
            fees = set()
            for c, m in labels.values():
                current = {c}
                for k in keys:
                    assert 0 <= m[k]-base[k] <= 1
                    if m[k] > base[k]:
                        current = {v+d for v in current for d in types[k]}
                fees.update(current)
            counts["structural matchings"] += len(labels)
            cache[key] = labels, keys, base, fees
        labels, keys, base, fees = cache[key]
        assert set(table) == fees
        for w, (M, bag) in table.items():
            assert len(M) == len(set(M))
            c, m = labels[frozenset(M)]
            assert all(t in types[k] for k, t in bag)
            assert Counter(k for k, _ in bag) == Counter(k for k in keys if m[k] > base[k])
            assert c+sum(t for _, t in bag) == w
        counts[kind+" tables"] += 1
        counts[kind+" witnesses"] += len(table)

    rows = induced_peel(V, E, y, counts, scalar=scalar, audit=audit)
    assert set(rows) == V-{y}
    for x, row in rows.items():
        assert set(row) == set(truth(V-{x, y}))
        for w, M in row.items():
            assert sorted(i for e in M for i in E[e][:2]) == sorted(V-{x, y})
            assert sum(E[e][2] for e in M) == w
        counts["final witnesses"] += len(row)
    counts["instances"] += 1


def test():
    rng = Random(20261218)
    counts = Counter()
    # Deleting the last pair forces the virtual edge replacing the first pair.
    E = [(u, v, v-u) for u, v in combinations(range(6), 2)
         if v//2-u//2 == 1 or (u, v) in ((0, 1), (4, 5))]
    check(range(6), E, 5, counts)
    assert counts["forced virtual"]

    # K=0 chains, then parallel edges forcing nested token substitution.
    for k in range(4, 8):
        V = frozenset(range(2*k))
        E = [(u, v, (0 if u//2 == v//2 else (1-2*(v%2))*(1 << (v//2))))
             for u, v in combinations(V, 2) if v//2-u//2 <= 1]
        T = oracle(V, E)
        assert set(T(V)) == {0} and len(T(V-{0, 2*k-2})) == 2**(k-2)
        check(V, E, 2*k-2, counts)
        E.extend((i, i+1, 1) for i in range(0, 2*k, 2))
        check(V, E, 2*k-1, counts)
    assert counts["retagged choices"]

    # All labelled simple bicritical graphs on 4 and 6 vertices.
    for n in (4, 6):
        V = frozenset(range(n))
        pairs = list(combinations(V, 2))
        for mask in range(1 << len(pairs)):
            if bin(mask).count("1") < 3*n//2:
                continue
            E = [(u, v, (u*v+mask+i) % 2) for i, (u, v) in enumerate(pairs)
                 if mask >> i & 1]
            T = oracle(V, E)
            if all(T(V-{u, v}) for u, v in pairs):
                check(V, E, mask % n, counts)
                counts["exhaustive graphs"] += 1

    for j in range(45):
        V, E = chain(3+j%3, rng, True)
        check(V, E, 0, counts)
    for j in range(48):
        k = 4+j%4
        V = frozenset(range(2*k))
        arcs = {(i-1 if j%3 == 1 else rng.randrange(i), i) for i in range(1, k)}
        pot = [rng.randrange(-10**80, 10**80) for _ in V]
        E = [(u, v, rng.randrange(-3, 4)+pot[u]+pot[v]) for u, v in combinations(V, 2)
             if u//2 == v//2 or (u//2, v//2) in arcs]
        if j%3 == 0:
            E.extend((u, v, c+1) for u, v, c in list(E) if u//2 == v//2)
        check(V, E, len(V)-1, counts)
    # More than two positive vertices, odd singleton components and even arms.
    for j in range(18):
        r = 1+j%3
        P, cells = list(range(r+2)), list(range(r+2, 2*r+2))
        arms = list(range(2*r+2, 2*r+8))
        E = [(p, u, rng.randrange(-8, 9)) for p in P for u in cells+arms]
        E.extend((u, v, w) for u, v in zip(arms[::2], arms[1::2]) for w in (1, 2))
        check(range(2*r+8), E, arms[-1], counts)
    assert counts["terminals"] == counts["instances"]
    assert counts["scalar calls"] == counts["checked scalar"]
    for key in ("variable", "virtual outside", "forced closed", "double increments",
                "single increments", "span over K", "repeated sets"):
        assert counts[key], key
    print(dict(counts))


if __name__ == "__main__":
    test()
