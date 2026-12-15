"""Check exact-color gap amplification on small inputs. No third-party packages."""

import argparse
import json
from collections import Counter, deque
from itertools import combinations, product


def stretch(case, scale):
    """Replace nonisolated vertices and edges as in stress.md.

    Input uses the repository format and must have no loops or isolated vertices.
    Parallel edges are allowed.
    """
    if type(scale) is not int or scale < 1:
        raise ValueError("scale must be a positive integer")
    n, edges = case["n"], case["edges"]
    degree = [0] * n
    for u, v, _ in edges:
        if u == v:
            raise ValueError("loops are not allowed")
        degree[u] += 1
        degree[v] += 1
    if not all(degree):
        raise ValueError("an isolated vertex already implies NO")

    length = 4 * scale + 3
    nodes = (length - 1) * len(edges)  # reserve connector interiors
    graph = []
    slots = []
    for d in degree:
        tail = nodes + 2 * d - 1
        slots.append(iter(range(nodes, tail, 2)))
        graph.extend([u, u + 1, 0] for u in range(nodes, tail - 1))
        nodes = tail

    for i, (u, v, red) in enumerate(edges):
        first = i * (length - 1)
        path = [next(slots[u]), *range(first, first + length - 1), next(slots[v])]
        for j, (a, b) in enumerate(zip(path, path[1:]), 1):
            graph.append([a, b, int(red and j < length and j % 4 == 3)])
    return {"n": nodes, "edges": graph, "r": case["r"] * scale}


def histogram(case):
    """Branch on the first remaining vertex, retaining edge multiplicities."""
    adj = [[] for _ in range(case["n"])]
    for u, v, red in case["edges"]:
        adj[min(u, v)].append((max(u, v), red))
    pending = [((1 << case["n"]) - 1, 0)]
    hist = Counter()
    while pending:
        mask, cost = pending.pop()
        if not mask:
            hist[cost] += 1
            continue
        bit = mask & -mask
        for v, red in adj[bit.bit_length() - 1]:
            if mask & (1 << v):
                pending.append((mask ^ bit ^ (1 << v), cost + red))
    return hist


def inspect_graph(case):
    """Check simplicity, maximum degree, induced matching and shortest cycle."""
    adj = [set() for _ in range(case["n"])]
    incident = set()
    for u, v, red in case["edges"]:
        assert u != v and v not in adj[u]
        adj[u].add(v)
        adj[v].add(u)
        if red:
            assert u not in incident and v not in incident
            incident.update([u, v])
    assert max(map(len, adj)) <= 3
    assert all(c or u not in incident or v not in incident for u, v, c in case["edges"])

    girth = float("inf")
    for start in range(len(adj)):
        dist = {start: 0}
        queue = deque([(start, None)])
        while queue:
            v, parent = queue.popleft()
            for w in adj[v]:
                if w == parent:
                    continue
                if w in dist:
                    girth = min(girth, dist[v] + 1 + dist[w])
                else:
                    dist[w] = dist[v] + 1
                    queue.append((w, v))
    return girth


def check(case, scale):
    new = stretch(case, scale)
    assert new["n"] == (4 * scale + 6) * len(case["edges"]) - case["n"]
    assert new["r"] == case["r"] * scale
    expected = Counter({scale * k: n for k, n in histogram(case).items()})
    assert histogram(new) == expected
    girth = inspect_graph(new)
    assert girth >= 4 * scale + 3
    return new, girth


def square():
    return {"n": 4, "edges": [[0, 1, 1], [1, 2, 0], [2, 3, 1], [3, 0, 0]], "r": 1}


def run():
    pairs = list(combinations(range(4), 2))
    total = 0
    for status in product((-1, 0, 1), repeat=len(pairs)):
        edges = [[u, v, c] for (u, v), c in zip(pairs, status) if c >= 0]
        if len({x for u, v, _ in edges for x in (u, v)}) < 4:
            continue
        for scale in (1, 2, 3):
            check({"n": 4, "r": 1, "edges": edges}, scale)
        total += 1
    print(f"4 vertices: {total} inputs without isolates, scales 1, 2, 3")
    check({"n": 2, "r": 1, "edges": [[0, 1, 1], [0, 1, 0], [0, 1, 1]]}, 2)
    check(
        {
            "n": 6,
            "r": 2,
            "edges": [[0, i, i % 2] for i in range(1, 6)] + [[1, 2, 0], [3, 4, 1], [4, 5, 0]],
        },
        3,
    )
    print("Parallel edges and a degree-5 input checked")
    new, girth = check(square(), 64)
    assert new["n"] < 64**2 and histogram(new) == {0: 1, 128: 1}
    print(
        f"Square: N={new['n']}, girth={girth}, target={new['r']}, "
        f"attainable={sorted(histogram(new))}"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--square", type=int, metavar="L", help="emit the scaled square in JSON")
    args = parser.parse_args()
    if args.square is None:
        run()
    else:
        print(json.dumps(stretch(square(), args.square)))
