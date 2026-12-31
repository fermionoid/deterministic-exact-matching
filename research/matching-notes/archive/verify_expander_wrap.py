"""Independent structural checks and exhaustive small matching counts."""

import argparse
from collections import Counter
from itertools import permutations
from random import Random

from expander_wrap import build


def perfect(n, edges, order):
    # Try every incident edge at the first free vertex. Prioritizing the
    # triangle vertices keeps the search small without forbidding any edge.
    adj = [[] for _ in range(n)]
    for i, (u, v, _) in enumerate(edges):
        adj[u].append((i, v))
        adj[v].append((i, u))
    used, ids = bytearray(n), []

    def visit(p):
        while p < n and used[order[p]]:
            p += 1
        if p == n:
            yield tuple(sorted(ids))
            return
        u = order[p]
        used[u] = 1
        for e, v in adj[u]:
            if not used[v]:
                used[v] = 1
                ids.append(e)
                yield from visit(p + 1)
                ids.pop()
                used[v] = 0
        used[u] = 0

    yield from visit(0)


def components(n, edges, color):
    adj = [[] for _ in range(n)]
    for u, v, w in edges:
        if color is None or w == color:
            adj[u].append(v)
            adj[v].append(u)
    seen = set()
    sizes = []
    for u in range(n):
        if u in seen:
            continue
        seen.add(u)
        vertices = [u]
        degree = 0
        for v in vertices:
            degree += len(adj[v])
            for x in adj[v]:
                if x not in seen:
                    seen.add(x)
                    vertices.append(x)
        if color is not None:
            assert degree == 2 * (len(vertices) - 1)
        sizes.append(len(vertices))
    return sizes


def structural(g):
    k, n, s, p = g.k, g.n, g.side, g.clouds
    assert (s - 1)**2 < k <= p == s*s
    assert n == 2*k + 40*p == 4*g.target
    assert g.edges[:len(g.original)] == g.original
    degree = [0] * n
    pairs = set()
    host = Counter()
    ports = set()
    for e, (u, v, w) in enumerate(g.edges):
        assert 0 <= u < n and 0 <= v < n and u != v and w in (0, 1)
        degree[u] += 1
        degree[v] += 1
        pair = tuple(sorted((u, v)))
        if e >= len(g.original):
            assert pair not in pairs
        pairs.add(pair)
        if w and min(u, v) >= 2*k and (u-2*k) % 4 == (v-2*k) % 4 == 0:
            for h in (u, v):
                assert 1 <= (h-2*k)//4 % 10 <= 8 and h not in ports
                ports.add(h)
            host[tuple((h-2*k)//40 for h in pair)] += 1
    assert max(degree) == 5
    # Count the eight neighbors (including the inverse maps) from the
    # lower numbered endpoint only, with multiplicities.
    expected = Counter()
    for i in range(p):
        x, y = divmod(i, s)
        for sign in (-1, 1):
            for bit in (0, 1):
                for j in (((x+sign*(2*y+bit)) % s)*s+y,
                          x*s+(y+sign*(2*x+bit)) % s):
                    if i < j:
                        expected[i, j] += 1
    assert host == expected
    assert components(n, g.edges, None) == [n]
    assert sorted(components(n, g.edges, 0)) == [40]*(p-k) + [42]*k
    # Check actual successor edges, including a ring split inside a cloud.
    edge_set = {(min(u, v), max(u, v), w) for u, v, w in g.edges}
    hubs = list(range(2*k, n, 4))
    for ring in (hubs[:5*p], hubs[5*p:]):
        for h, nxt in zip(ring, ring[1:] + ring[:1]):
            b = h + 2
            assert (min(b, nxt), max(b, nxt), 1) in edge_set
    for i in range(k):
        assert (2*i, hubs[10*i], 0) in edge_set
        assert (2*i+1, hubs[10*i], 1) in edge_set
    red = components(n, g.edges, 1)
    assert max(red) <= 12
    return max(red)


def exhaustive(k, edges):
    g = build(k, edges)
    structural(g)
    assert g.original == tuple(edges)
    expected = Counter()
    target = {}
    for m in perfect(2*k, edges, range(2*k)):
        cost = sum(edges[e][2] for e in m)
        for shift in (0, 10*g.clouds, 10*g.clouds, 20*g.clouds):
            expected[cost + shift] += 1
        if cost == k // 2:
            for active in (0, 1):
                w = g.lift(reversed(m), active)
                assert w not in target
                target[w] = m
    hubs = list(range(2*k, g.n, 4))
    order = [h+d for h in hubs for d in (3, 1, 2)] + hubs + list(range(2*k))
    actual = Counter()
    for w in perfect(g.n, g.edges, order):
        assert all(e < len(edges) or (e < len(edges)+50*g.clouds
                   and (e-len(edges)) % 5 != 2) for e in w)
        cost = sum(g.edges[e][2] for e in w)
        actual[cost] += 1
        if cost == g.target:
            assert target.pop(w) == g.project(reversed(w))
    assert actual == expected and not target
    return actual[g.target]


def blue(k):
    return [(2*i, 2*i+1, 0) for i in range(k)]


def paths(vertices, size):
    return [(u, v, 1) for i, (u, v) in enumerate(zip(vertices, vertices[1:]))
            if (i+1) % size]


def random_core(k, rng):
    vertices = list(range(2*k))
    rng.shuffle(vertices)
    edges = blue(k)
    for i in range(0, 2*k, 4):
        edges += paths(vertices[i:i+4], rng.choice((2, 4)))
    rng.shuffle(edges)
    return [(v, u, w) if rng.randrange(2) else (u, v, w) for u, v, w in edges]


def invalid(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise AssertionError("expected ValueError")


def run(full):
    for k in (0, -2, 1, 3):
        invalid(build, k, blue(k))
    for red in ([], [(0, 1, 1)], [(0, 1, 1), (0, 1, 1), (2, 3, 1)],
                [(0, 1, 1), (0, 2, 1), (0, 3, 1)], [(0, 4, 1)],
                [(0, 0, 1)], [(2, 3, 2)]):
        invalid(build, 2, blue(2) + red)
    simple = blue(4) + paths([0, 2, 1, 3, 4, 6, 5, 7], 2)
    invalid(build, 4, simple[1:])
    invalid(build, 4, simple + [simple[0]])
    g = build(4, simple)
    invalid(g.lift, range(4))
    invalid(g.lift, (0, 0, 4, 5))
    invalid(g.lift, (-1,))
    invalid(g.lift, (2, 3, 4, 5), 2)
    invalid(g.project, g.lift((2, 3, 4, 5))[:-1])
    assert exhaustive(4, simple) == 4
    assert structural(build(4, blue(4)+paths([1, 3, 5, 7, 0, 2, 4, 6], 4))) == 12
    # Every labeled P2+P2 or P4 on the four original vertices.
    cores = {tuple(sorted((min(u, v), max(u, v), w) for u, v, w in paths(perm, size)))
             for perm in permutations(range(4)) for size in (2, 4)}
    assert len(cores) == 15
    counts = [exhaustive(2, blue(2) + list(red)) for red in sorted(cores)]
    assert min(counts) == 0 < max(counts)
    rng = Random(4139)
    for k in (4, 6, 8):
        for _ in range(40 if full else 3):
            counts.append(exhaustive(k, random_core(k, rng)))
    sizes = [10, 18, 26, 36, 52, 128, 512] if full else [10, 18, 36]
    for k in sizes:
        structural(build(k, random_core(k, rng)))
    print(f"OK: {1+len(counts)} exhaustive instances, "
          f"{4+sum(counts)} wrapped target witnesses, structural checks through k={max(sizes)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--full", action="store_true")
    run(parser.parse_args().full)
