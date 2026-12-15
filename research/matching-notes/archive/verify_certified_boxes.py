"""Independent PM recursion for both directions of certified_boxes."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from random import Random

if __package__:
    from .certified_boxes import certified_boxes, _layouts, _moduli
    from .exposure import Shore
else:
    from certified_boxes import certified_boxes, _layouts, _moduli
    from exposure import Shore


def subsets(points):
    points = tuple(points)
    for k in range(len(points) + 1):
        yield from combinations(points, k)


def check(n, edges, ports, stats):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        if u != v:
            adj[u].add(v)
            adj[v].add(u)

    @lru_cache(None)
    def pm(live):
        if not live:
            return True
        u = min(live)
        return any(pm(live - {u, v}) for v in adj[u] & live)

    V = frozenset(range(n))
    truth = {frozenset(S) for S in subsets(ports) if pm(V.difference(S))}
    shore = Shore(n, edges, ports)
    boxes = set()
    actual = set()
    for box in certified_boxes(shore):
        assert box not in boxes
        boxes.add(box)
        assert all(X and X <= shore.ports for X in box)
        assert all(X.isdisjoint(Y) for X, Y in combinations(box, 2))
        for choice in product(*box):
            exposed = frozenset(choice)
            assert exposed in truth, (n, edges, ports, box, exposed)
            actual.add(exposed)
            stats["transversals"] += 1
        if 2 <= len(box) < shore.d and any(len(X) > 1 for X in box):
            stats["nonsingleton low-layer boxes"] += 1
    assert truth == actual, (n, edges, ports, truth - actual)
    stats["graphs"] += 1
    stats["boxes"] += len(boxes)
    stats["exposures"] += len(truth)
    return boxes


def active_triangles(k, stats):
    # k disjoint triangles have one private column each per vertex.
    # Each singleton row can use either of its own two columns. A two-slot
    # exposure from these columns forces every triangle to use all 3 edges.
    m = 2 + 3 * k
    n = 2 * m + 2
    edges = []
    for i in range(k):
        tri = range(m + 2 + 3 * i, m + 5 + 3 * i)
        edges.extend(combinations(tri, 2))
        edges.extend(zip(tri, range(2 + 3 * i, 5 + 3 * i)))
    for j in (0, 1):
        edges.extend([(n - 2 + j, j), (n - 2 + j, m + j)])
    boxes = check(n, edges, range(m + 2), stats)
    target = (frozenset((0, m)), frozenset((1, 1 + m)))
    assert target in boxes, (k, boxes)
    stats["forced active blocks"] += k


def main():
    rng = Random(83013)
    stats = Counter()
    for n in range(6):
        for edges in subsets(combinations(range(n), 2)):
            # All ports through n=4. At n=5 relabel to a prefix of size p.
            options = subsets(range(n)) if n < 5 else (range(p) for p in range(n + 1))
            for ports in options:
                check(n, edges, ports, stats)
    for n in (6, 7, 8, 9, 10):
        for _ in range(120):
            edges = [e for e in combinations(range(n), 2) if not rng.randrange(3)]
            if edges:
                edges.extend([edges[0], edges[0][::-1], (n - 1, n - 1)])
            check(n, edges, rng.sample(range(n), rng.randrange(1, min(n, 7) + 1)), stats)
    # A route ending at port 0 must be allowed to depend on which triangle
    # column is retained. No one fixed trace of 0 works in all three choices.
    edges = [(5, 6), (6, 7), (5, 7), (0, 5), (1, 5), (2, 6), (3, 7)]
    check(8, edges, range(5), stats)
    # A GE neighbor of the triangle is needed as an auxiliary column.
    edges = [(0, 1), (1, 2), (0, 2), (0, 5), (3, 5), (4, 5),
             (1, 6), (2, 7), (3, 8), (4, 9), (3, 10), (4, 11)]
    check(12, edges, range(6, 12), stats)
    active_triangles(1, stats)
    active_triangles(2, stats)
    assert (0, (5, 3)) in set(_layouts(6, [5, 3]))
    # A genuinely compressed hash universe, independent of small graphs.
    n, d = 10**9, 2
    mods = _moduli(n, d)
    assert max(mods) < n
    for _ in range(300):
        tokens = rng.sample(range(n), 3 * d**3 // 2)
        assert any(len({x % m for x in tokens}) == len(tokens) for m in mods)
    print(stats)


if __name__ == "__main__":
    main()
