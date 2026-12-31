"""Compare two numberings of the quintic and enumerate four two-hub families.

The public numbering is from fermionoid's research/finite-types.md, section 7.
See relations.md for the comparison and the range of the finite checks.
"""

from collections import Counter
from itertools import combinations, combinations_with_replacement

E = [
    (0, 4),
    (0, 6),
    (0, 11),
    (1, 2),
    (1, 3),
    (1, 5),
    (2, 9),
    (2, 11),
    (3, 6),
    (3, 8),
    (4, 6),
    (4, 7),
    (5, 7),
    (5, 10),
    (7, 9),
    (8, 9),
    (8, 10),
    (10, 11),
]
order = [168201, 82337, 43154, 133730, 43276, 26124, 70740, 67940]


def quintic():
    assert len(E) == len(set(E)) == 18
    M = {
        sum(1 << i for i in P): P
        for P in combinations(range(18), 6)
        if len({v for i in P for v in E[i]}) == 12
    }
    assert set(M) == set(order)
    # Map our edge masks to the edge order in finite-types.md, section 7.
    rename = (0, 7, 2, 5, 10, 9, 11, 4, 8, 3, 6, 1)
    public_edges = [
        (1, 2),
        (2, 3),
        (3, 4),
        (0, 1),
        (4, 10),
        (11, 5),
        (0, 10),
        (0, 11),
        (10, 11),
        (1, 6),
        (2, 7),
        (3, 8),
        (4, 9),
        (5, 7),
        (6, 8),
        (7, 9),
        (8, 5),
        (9, 6),
    ]
    index = {frozenset(pair): i for i, pair in enumerate(public_edges)}
    mapping = [index[frozenset((rename[u], rename[v]))] for u, v in E]
    assert sorted(mapping) == list(range(18))
    # Each tuple here is an ascending list of public edge IDs for one perfect matching.
    public_pm = [
        (1, 3, 4, 5, 14, 15),
        (1, 3, 8, 12, 13, 14),
        (2, 3, 8, 10, 16, 17),
        (3, 4, 5, 10, 11, 17),
        (0, 2, 5, 6, 14, 15),
        (5, 6, 9, 10, 11, 12),
        (0, 4, 7, 11, 13, 17),
        (1, 4, 7, 9, 15, 16),
    ]
    ids = [public_pm.index(tuple(sorted(mapping[j] for j in M[m]))) for m in order]
    print("Our matching indices in public order", ids)
    assert sorted(ids[j] for j in (0, 2, 5, 7, 7)) in ([0, 0, 2, 5, 6], [1, 3, 3, 4, 7])
    for d in range(1, 6):
        fibers = {}
        for X in combinations_with_replacement(range(8), d):
            key = tuple(sorted(e for j in X for e in M[order[j]]))
            fibers.setdefault(key, []).append(X)
        large = [L for L in fibers.values() if len(L) > 1]
        assert large == ([] if d < 5 else [[(0, 2, 5, 7, 7), (1, 3, 4, 4, 6)]])
        print(d, len(fibers), large)
    # Omit M0 whose coefficient in the displayed relation has absolute value 1.
    rows = [sum((e in M[z]) << j for j, z in enumerate(order[1:])) for e in range(18)]
    mask = {}
    selected = []
    for e, row in enumerate(rows):
        while row:
            col = row.bit_length() - 1
            if col not in mask:
                mask[col] = row
                selected.append(e)
                break
            row ^= mask[col]
    assert len(mask) == 7
    print("independent rows on M1..M7 modulo two", selected)


def family(k, form):
    # x_i = i, z_i = k+i. p, q are singletons or odd paths.
    edges = []

    def add(u, v, w=0):
        edges.append((u, v, w))
        return len(edges) - 1

    for i in range(k):
        add(i, k + i)
    for i in range(k - 1):
        add(i, i + 1)
    t = k // 2
    if form == "red":
        path = [0, *range(6 * k - 2, 6 * k - 2 + 2 * (t - 2)), k - 1]
        for i, (u, v) in enumerate(zip(path, path[1:])):
            add(u, v, 1 - i % 2)
    elif form != "open":
        add(0, k - 1, t - 1)
    contacts = []
    for s in range(2):
        if form == "red":
            root = 2 * k + s * (2 * k - 1)
            for j in range(k - 1):
                add(root + 2 * j, root + 2 * j + 1, int(s == 0 and j % 2 == 1))
                add(root + 2 * j + 1, root + 2 * j + 2, int(s == 1 and j % 2 == 0))
            contacts.append([add(root + 2 * i, k + i) for i in range(k)])
        else:
            h = 2 * k + s

            def price(i):
                return t - (i + 1) // 2 if s else i // 2

            contacts.append([add(h, k + i, price(i)) for i in range(k)])
            if form != "core":
                for i in range(k):
                    add(h, i, price(i))
    if form in {"brick", "open"}:
        add(2 * k, 2 * k + 1, t - 1)
    return edges, contacts


def enumerate_pm(E, deleted=()):
    n = 1 + max(max(u, v) for u, v, _ in E)
    adj = [[] for _ in range(n)]
    for j, (u, v, _) in enumerate(E):
        adj[u].append((v, j))
        adj[v].append((u, j))

    def visit(active, chosen, price):
        if not active:
            yield chosen, price
            return
        u = min(active, key=lambda a: sum(b in active for b, _ in adj[a]))
        for v, j in adj[u]:
            if v in active:
                yield from visit(active - {u, v}, chosen | (1 << j), price + E[j][2])

    yield from visit(set(range(n)) - set(deleted), 0, 0)


def rank2(cols):
    basis = {}
    for c in cols:
        while c:
            p = c.bit_length()
            if p not in basis:
                basis[p] = c
                break
            c ^= basis[p]
    return len(basis)


def verify(k, form, tally):
    E, (P, Q) = family(k, form)
    n = 1 + max(max(u, v) for u, v, _ in E)
    if form == "red":
        degree = Counter(x for u, v, w in E for x in (u, v))
        assert max(degree.values()) == 3 and n == 6 * k + 2 * (k // 2) - 6
        assert all(w in (0, 1) for _, _, w in E)
    assert len(set(tuple(sorted((u, v))) for u, v, w in E)) == len(E)
    t = k // 2
    all_pm = list(enumerate_pm(E))
    assert (
        len(all_pm)
        == {"red": 2 * k, "core": 2 * k, "brick": 4 * k + 1, "open": 4 * k - 1}[form]
    )
    assert set(w for _, w in all_pm) == (
        {t - 1, t} if form == "open" else {t - 1, t, t + k - 2}
    )
    assert rank2(m for m, _ in all_pm) == len(all_pm) - (form != "open")
    counts = Counter()
    for m, w in all_pm:
        a = [i for i, e in enumerate(P) if (m >> e) & 1]
        b = [i for i, e in enumerate(Q) if (m >> e) & 1]
        if not a or not b:
            assert form in {"open", "brick"}
            continue
        i, j = a[0], b[0]
        assert len(a) == len(b) == 1
        assert (i - j) % k in {1, k - 1}
        if (i, j) == (k - 1, 0):
            assert w == t + k - 2
        else:
            assert w == t - 1 + int(i == j + 1)
        for e in range(len(E)):
            if (m >> e) & 1:
                counts[e] += 1 if (i - j) % k == 1 else -1
    if form != "open":
        assert not any(counts.values())
    if form in {"open", "brick"}:
        for u, v in combinations(range(n), 2):
            assert next(enumerate_pm(E, (u, v)), None) is not None
            tally["two-deletions"] += 1
        if form == "open":
            assert sorted(w for m, w in enumerate_pm(E, (0, k - 1))) == [0, k - 1]
    tally["graphs"] += 1
    tally["perfect matchings"] += len(all_pm)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Please run without -O")
    quintic()
    totals = Counter()
    for k in range(4, 17):
        for form in ("core", "red", "brick", "open"):
            verify(k, form, totals)
    assert totals == {"graphs": 52, "perfect matchings": 1560, "two-deletions": 6734}
    print(dict(totals))
