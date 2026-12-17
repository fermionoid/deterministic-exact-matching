"""The literal row/column union versus filled strips in directed-deletion.md.

A rectangular crossing is a shared directed edge. Every horizontal and
vertical gap has a private subdivision vertex. We check reachability in
the induced subgraph, which even allows extra arcs between retained
vertices. The standard-library test checks the linkage part of the closing
claim for k up to two and separately the middle-column rotations.
"""
from itertools import combinations
from math import comb
from collections import deque
import argparse


def wall(m=2, filled=True):
    h, c = 2*m+2, 2*(m+2)+m*(m+1)
    width = c+2
    height = 2*width
    left, right = 1, width-2
    top, bottom = 2, h+1
    assert top % 2 == 0 and bottom < height-1
    # Zero-based first band row points right. Its final column is outside.
    vertices = set()
    edges = []
    entry, exit_ = [], []
    for r in range(height):
        for j in range(width):
            p = (r, j, 0)
            q = (r, j, 1)
            edges.append((p, q))
            row = top <= r <= bottom
            col = left <= j <= right
            if row or col:
                vertices.update((p, q))
            v = (r, j, 2)
            edges.extend(((q, v), (v, ((r+1) % height, j, 0))))
            if col or (filled and top <= r < bottom):
                vertices.add(v)
            k = j + (1 if r % 2 == 0 else -1)
            if 0 <= k < width:
                u = (r, j, 3)
                edges.extend(((q, u), (u, (r, k, 0))))
                if row or (filled and col and left <= k <= right):
                    vertices.add(u)
            if not col:
                if r == top:
                    entry.append(p)
                if r == bottom:
                    exit_.append(q)
            if not row:
                if j == (left if r % 2 == 0 else right):
                    entry.append(p)
                if j == (right if r % 2 == 0 else left):
                    exit_.append(q)
    assert len(entry) == len(exit_) and not set(entry) & set(exit_)
    number = {x: i for i, x in enumerate(sorted(vertices))}
    adj = [[] for _ in vertices]
    for u, v in edges:
        if u in number and v in number:
            adj[number[u]].append(number[v])
    return adj, [number[p] for p in entry], [number[q] for q in exit_], number[top, width-1, 0]


def reach(adj, start, deleted):
    seen = {deleted}
    if start != deleted:
        queue = deque([start])
        seen.add(start)
        while queue:
            for y in adj[queue.popleft()]:
                if y not in seen:
                    seen.add(y)
                    queue.append(y)
    seen.remove(deleted)
    return seen


def test_linkages(m):
    literal, _, S, t = wall(m, False)
    reached = reach(literal, t, -1)
    assert len(reached) == 2 and reached.isdisjoint(S)
    adj, T, S, _ = wall(m)
    for start in T:
        assert set(S) <= reach(adj, start, -1)
    for deleted in range(len(adj)):
        # If a 2x2 choice cannot be linked, Menger gives a deletion
        # of at most one vertex after which both starts miss both exits.
        missing = [set(S) - reach(adj, start, deleted) for start in T]
        assert all(len(a & b) <= 1 for a, b in combinations(missing, 2))
    return {"order": m*(m+1)+2*(m+2)+2, "vertices": len(adj),
            "literal_exits_reachable": 0, "one_path": len(T)*len(S),
            "two_paths": comb(len(T), 2)*comb(len(S), 2)}


def test_turns(m):
    h = 2*m+2
    checked = 0
    for direction in [0, 1]:
        rows = list(range(direction, h, 2))
        for k in range(1, m+1):
            for used in combinations(rows, k):
                for spare in set(rows)-set(used):
                    ordered = sorted(used, key=lambda r: (r-spare) % h)
                    moves = [(ordered[-1], spare)]
                    moves += [(ordered[i], ordered[i+1]) for i in range(k-2, -1, -1)]
                    moves.append((spare, ordered[0]))
                    occupied = set(used)
                    wraps = 0
                    for source, dest in moves:
                        occupied.remove(source)
                        assert dest not in occupied
                        r = source
                        while r != dest:
                            r = (r+1) % h
                            wraps += int(r == 0)
                            assert r not in occupied
                        occupied.add(dest)
                    assert wraps == 1 and occupied == set(used)
                    checked += 1
    return checked


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--quick", action="store_true")
    args = cli.parse_args()
    if args.quick:
        adj, T, S, t = wall(2, False)
        assert reach(adj, t, -1).isdisjoint(S)
        adj, T, S, t = wall(2, True)
        assert set(S) <= reach(adj, t, -1)
        print("The selected entry reaches none of 28 exits, then all 28 after filling.")
    else:
        print(test_linkages(2))
    print("rotations", sum(test_turns(m) for m in range(2, 8)))
