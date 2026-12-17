"""Round 88. Exhaustive graph check using only the edge rules."""
from collections import Counter
from itertools import product


def graph(m, tagged):
    N = 1 << m
    groups = m if tagged else N
    sides = {}
    edges = []
    existing = set()

    def vertex(v, left):
        if v in sides:
            assert sides[v] == left
        sides[v] = left
        return v

    def edge(v, w, red=False, x=0, u=0, y=0):
        assert sides[v] != sides[w]
        if not sides[v]:
            v, w = w, v
        assert (v, w) not in existing
        existing.add((v, w))
        edges.append((v, w, int(red), x, u, y))

    for j in range(m):
        k = max(2, 1 << j)
        for t in range(k):
            v = vertex(("L", j, t), True)
            edge(v, vertex(("R", j, t), False))
            edge(v, vertex(("R", j, (t+1) % k), False),
                 t < (1 << j), x=(1 << j) if t == 0 else 0)

    def path(k, prime):
        b = [vertex(("p" if prime else "b", i), not prime) for i in range(k)]
        for i in range(1, k):
            a = vertex(("q" if prime else "a", i), prime)
            edge(b[i-1], a, not prime)
            edge(b[i], a)
        return b

    b, p = path(N, False), path(groups, True)
    if not tagged:
        for i in range(N):
            edge(b[i], p[i], y=1 << i)
    else:
        for t in range(m):
            d, e = vertex(("d", t), True), vertex(("e", t), False)
            edge(p[t], d, u=1 << t)
            edge(d, e)
            for i in range(N):
                edge(b[i], e, y=1 << (m*i+t))
    # A branching heuristic, no choices are forced in advance.
    priority = {label: j for j, label in enumerate("aqpdbeLR")}
    def order(v):
        if v[0] in ("L", "R"):
            return (6, v[1], v[2], v[0])
        return (priority[v[0]], v[1])
    vertices = sorted(sides, key=order)
    assert sum(sides.values()) * 2 == len(vertices)
    return vertices, edges


def enumerate_pm(vertices, edges):
    ix = {v: 1 << i for i, v in enumerate(vertices)}
    adj = {bit: [] for bit in ix.values()}
    for h, (v, w, r, x, u, y) in enumerate(edges):
        adj[ix[v]].append((ix[w], r, x, u, y, 1 << h))
        adj[ix[w]].append((ix[v], r, x, u, y, 1 << h))

    def rec(free, count, xs, us, ys, match):
        if not free:
            yield count, xs, us, ys, match
            return
        k = free & -free
        rest = free ^ k
        for bit, r, x, u, y, h in adj[k]:
            if bit & rest:
                yield from rec(rest ^ bit, count+r, xs | x, us | u, ys | y,
                               match | h)

    yield from rec((1 << len(vertices))-1, 0, 0, 0, 0, 0)


def audit(m, tagged):
    N = 1 << m
    g = m if tagged else 1
    vs, es = graph(m, tagged)
    assert len(vs) == (4*N+4*m-2 if tagged else 6*N-2)
    assert len(es) == (4*N+4*m-4+m*N if tagged else 7*N-4)
    deg = Counter(v for e in es for v in e[:2])
    assert max(deg.values()) == (N+1 if tagged else (2 if m == 1 else 3))
    assert max(Counter(v for e in es if e[2] for v in e[:2]).values()) == 1
    assert sum(e[2] for e in es) == 2*N-2
    all_seen = set()
    targets = {}
    covered = 0
    for red, x, u, y, match in enumerate_pm(vs, es):
        assert match.bit_count()*2 == len(vs)
        assert y.bit_count() == 1
        i, a = divmod(y.bit_length()-1, g)
        assert u == ((1 << a) if tagged else 0)
        assert red == x+i
        assert (x, i, a) not in all_seen
        all_seen.add((x, i, a))
        if red == N-1:
            assert (x, u) not in targets
            targets[x, u] = y
            covered |= match
    assert all_seen == set(product(range(N), range(N), range(g)))
    assert len(targets) == g*N and set(targets.values()) == {1 << j for j in range(g*N)}
    if tagged:
        # Set the last marker to 1. Its group can be identified by u-mask 0.
        omitted = {(x, u & ((1 << (m-1))-1)): y for (x, u), y in targets.items()}
        assert len(omitted) == g*N
        ell = 2*m-1
        if m == 5:
            assert len(omitted) == 160 > 2*(ell**2-ell+2) == 148
        if m == 7:
            assert len(omitted) == 896 > 2*(1+ell*(2*ell-1)) == 652
    unused = [e[:2] for h, e in enumerate(es) if not (covered >> h) & 1]
    assert unused == ([(("d", 0), ("e", 0))] if tagged and m == 1 else [])
    print("tag" if tagged else "base", m, len(vs), len(es), max(deg.values()),
          len(all_seen), len(targets), covered.bit_count(), len(set(targets.values())))


if __name__ == "__main__":
    print("family m V E maxdeg all_PM target_PM covered_E distinct_y")
    for m in range(1, 8):
        for tagged in (False, True):
            audit(m, tagged)

