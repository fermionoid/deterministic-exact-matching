"""Small checks of the cylindrical-wall closing argument in fixed-group.md.

Suppress the interior of the shared directed segment of each crossing. Each
resulting grid site has capacity one. An input site and an output site are
chosen exactly where an external leg meets the protected cross. The code
uses no matching or flow package.
"""

from itertools import combinations
from collections import deque
from random import Random


def disjoint_routes(arcs, sources, sinks):
    # All row and column directions are explicit in arcs.
    out = {}
    s, t = "source", "sink"

    def edge(u, v):
        out.setdefault(u, set()).add(v)
        out.setdefault(v, set())

    for v in {p for e in arcs for p in e}:
        edge((v, 0), (v, 1))
    for u, v in arcs:
        edge((u, 1), (v, 0))
    for v in sources:
        edge(s, (v, 0))
    for v in sinks:
        edge((v, 1), t)
    for _ in range(len(sources)):
        prev = {s: s}
        queue = deque([s])
        while queue and t not in prev:
            u = queue.popleft()
            for v in out[u]:
                if v not in prev:
                    prev[v] = u
                    queue.append(v)
        if t not in prev:
            return False
        x = t
        while x != s:
            u = prev[x]
            out[u].remove(x)
            out[x].add(u)
            x = u
    return True


def flank(k, height, top, first, last, width, east):
    # The outer part has 'top' columns. Rows first through last-1 are protected.
    # east=1 means we are on the left flank, east=-1 on the right.
    cols = range(top+width)
    vertices = {(i, j) for i in cols for j in range(height)
                if i >= top or first <= j < last}
    incoming = {(i, first) for i in range(top)}
    outgoing = {(i, last-1) for i in range(top)}
    edges = []
    for i, j in vertices:
        step = east*(-1)**j
        for v in ((i, (j+1) % height), (i+step, j)):
            if v in vertices:
                edges.append(((i, j), v))
        if i == top and not first <= j < last:
            (incoming if step == 1 else outgoing).add((i, j))
    assert incoming.isdisjoint(outgoing)
    tests = 0
    for a in range(k+1):
        for b in range(k+1):
            if a+b == 0:
                continue
            # Extra interface ports on distinct central rows.
            direction = 1 if a > b else -1
            extra = [(top+width-1, j) for j in range(first, last)
                     if east*(-1)**j == direction][:abs(a-b)]
            assert len(extra) == abs(a-b)
            for start in combinations(sorted(incoming), a):
                for end in combinations(sorted(outgoing), b):
                    left = list(start)+(extra if b > a else [])
                    right = list(end)+(extra if a > b else [])
                    assert len(left) == len(right) == max(a, b)
                    assert disjoint_routes(edges, left, right)
                    tests += 1
    return tests


def shift(rows, height, cut):
    # One spare track, then a cyclic shift of all occupied tracks.
    active = set(rows[:-1])
    assert len(active) == len(rows)-1 > 0
    traversals = [0]*height
    f = len(rows)-1
    moves = [(rows[j], rows[j+1]) for j in range(f-1, -1, -1)]+[(rows[-1], rows[0])]
    for a, b in moves:
        assert a in active and b not in active
        active.remove(a)
        while a != b:
            assert a not in active
            traversals[a] += 1
            a = (a+1) % height
        active.add(b)
    assert active == set(rows[:-1])
    assert traversals[cut] == 1 and min(traversals) == max(traversals) == 1


def main():
    tests = sum(flank(2, 10, 3, 2, 8, 4, s) for s in (-1, 1))
    print("Boundary cases routed by integral flow", tests)
    rng = Random(140776)
    cnt = 0
    for f in range(1, 17):
        height = 4*f+8
        for direction in (0, 1):
            for _ in range(80):
                rows = sorted(rng.sample(range(direction, height, 2), f+1))
                shift(rows, height, rng.randrange(height))
                cnt += 1
    print("Cyclic shifts with exactly one extra winding", cnt)


if __name__ == "__main__":
    main()
