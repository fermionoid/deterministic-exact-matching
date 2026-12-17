"""Direct checks for the three-level family and the growing relation degree.
No LP or matching library needed. Vertex and pair indices start at zero.
"""
from collections import Counter
from itertools import combinations


def family(k, form):
    # x_i = i, z_i = k+i. p, q are singletons or odd paths.
    edges = []
    def add(u, v, w=0):
        edges.append((u, v, w))
        return len(edges)-1
    for i in range(k):
        add(i, k+i)
    for i in range(k-1):
        add(i, i+1)
    t = k//2
    if form == "red":
        path = [0, *range(6*k-2, 6*k-2+2*(t-2)), k-1]
        for i, (u, v) in enumerate(zip(path, path[1:])):
            add(u, v, 1-i%2)
    elif form != "open":
        add(0, k-1, t-1)
    contacts = []
    for s in range(2):
        if form == "red":
            root = 2*k+s*(2*k-1)
            for j in range(k-1):
                add(root+2*j, root+2*j+1, int(s == 0 and j%2 == 1))
                add(root+2*j+1, root+2*j+2, int(s == 1 and j%2 == 0))
            contacts.append([add(root+2*i, k+i) for i in range(k)])
        else:
            h = 2*k+s
            def price(i):
                return t-(i+1)//2 if s else i//2
            contacts.append([add(h, k+i, price(i)) for i in range(k)])
            if form != "core":
                for i in range(k):
                    add(h, i, price(i))
    if form in {"brick", "open"}:
        add(2*k, 2*k+1, t-1)
    return edges, contacts


def enumerate_pm(E, deleted=()):
    n = 1+max(max(u, v) for u, v, _ in E)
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
                yield from visit(active-{u, v}, chosen | (1 << j), price+E[j][2])
    yield from visit(set(range(n))-set(deleted), 0, 0)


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
    n = 1+max(max(u, v) for u, v, _ in E)
    if form == "red":
        degree = Counter(x for u, v, w in E for x in (u, v))
        assert max(degree.values()) == 3 and n == 6*k+2*(k//2)-6
        assert all(w in (0, 1) for _, _, w in E)
    assert len(set(tuple(sorted((u, v))) for u, v, w in E)) == len(E)
    t = k//2
    all_pm = list(enumerate_pm(E))
    assert len(all_pm) == {"red": 2*k, "core": 2*k, "brick": 4*k+1, "open": 4*k-1}[form]
    assert set(w for _, w in all_pm) == ({t-1, t} if form == "open" else {t-1, t, t+k-2})
    assert rank2(m for m, _ in all_pm) == len(all_pm)-(form != "open")
    counts = Counter()
    for m, w in all_pm:
        a = [i for i, e in enumerate(P) if (m >> e) & 1]
        b = [i for i, e in enumerate(Q) if (m >> e) & 1]
        if not a or not b:
            assert form in {"open", "brick"}
            continue
        i, j = a[0], b[0]
        assert len(a) == len(b) == 1
        assert (i-j)%k in {1, k-1}
        if (i, j) == (k-1, 0):
            assert w == t+k-2
        else:
            assert w == t-1+int(i == j+1)
        for e in range(len(E)):
            if (m >> e) & 1:
                counts[e] += 1 if (i-j)%k == 1 else -1
    if form != "open":
        assert not any(counts.values())
    if form in {"open", "brick"}:
        for u, v in combinations(range(n), 2):
            assert next(enumerate_pm(E, (u, v)), None) is not None
            tally["two-deletions"] += 1
        if form == "open":
            assert sorted(w for m, w in enumerate_pm(E, (0, k-1))) == [0, k-1]
    tally["graphs"] += 1
    tally["perfect matchings"] += len(all_pm)


if __name__ == "__main__":
    totals = Counter()
    for k in range(4, 17):
        for form in ("core", "red", "brick", "open"):
            verify(k, form, totals)
    print(dict(totals))
