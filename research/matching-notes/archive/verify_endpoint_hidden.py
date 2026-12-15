"""Exhaustive small-instance checks for endpoint_hidden.md, parts of sections 2 and 4.

The optimization calls for the observation basis are replaced by enumeration.
This does not solve the certificate LP or implement the full recursive solver.
"""
from fractions import Fraction as F
from itertools import combinations
from random import Random

from endpoint_motion import obstruction
from verify_endpoint_motion import witnesses


def sub(a, b):
    return tuple(x-y for x, y in zip(a, b))


def vec(ids, length):
    return tuple(int(j in ids) for j in range(length))


def reduce(v, rows):
    for i, w in sorted(rows.items()):
        if v[i]:
            v = tuple(a-v[i]*b for a, b in zip(v, w))
    return v


def extend(v, rows):
    v = reduce(v, rows)
    if any(v):
        j = next(i for i, x in enumerate(v) if x)
        rows[j] = tuple(F(x)/v[j] for x in v)
        return True
    return False


def basis(ms, length, order):
    rows, pairs = {}, []
    while True:
        classes = {x: reduce(vec(x, length), rows) for x in ms}

        def nontrivial(family):
            return len({classes[x] for x in family}) > 1

        if not nontrivial(ms):
            return pairs
        current = ms
        fixed = set()
        for e in order:
            inside = [x for x in current if e in x]
            if nontrivial(inside):
                current = inside
                fixed.add(e)
        x = current[0]
        y = next(y for y in current if classes[y] != classes[x])
        assert (x & y) == fixed
        assert extend(sub(vec(y, length), vec(x, length)), rows)
        pairs.append((x, y))


def single_cycle(edges, x, y):
    diff = x ^ y
    if not diff:
        return False
    seen = set(edges[min(diff)][:2])
    while True:
        old = len(seen)
        for i in diff:
            u, v = edges[i][:2]
            if {u, v} & seen:
                seen.update((u, v))
        if len(seen) == old:
            return len(seen) == len(diff)


def run(n, edges, rng):
    ms = [frozenset(w) for w in witnesses(set(range(n)), edges)]
    if len(ms) < 2:
        return (0,)*5
    g = [i[2] for i in edges]
    d = max(g)
    if not d:
        return (0,)*5
    a = 0
    for h in range(1, d+1):
        binary = [(u, v, int(c == h)) for u, v, c in edges]
        while obstruction(n, binary, 1, a+1, filters=True) is not None:
            a += 1
    p = {x: tuple(sum(g[i] == h for i in x) for h in range(1, d+1))
         for x in ms}
    order = list(range(len(edges)))
    rng.shuffle(order)
    pairs = basis(ms, len(edges), order)
    for x, y in pairs:
        assert single_cycle(edges, x, y)
        assert max(map(abs, sub(p[y], p[x]))) <= a+1
    # If the supplied dimension is two, also test a nontrivial projection.
    q = {x: (sum(p[x]),) for x in ms}
    count = split = too_big = 0
    for x, y in combinations(ms, 2):
        if not single_cycle(edges, x, y):
            continue
        count += 1
        changed = max(map(abs, sub(p[y], p[x]))) > a
        can = False
        for z in ms:
            if not (x & y) <= z:
                continue
            if any(p[z] == p[w] and len(w-z) <= a+1 and
                   (len(z & u) > len(x & y) or not single_cycle(edges, z, u))
                   for w, u in ((x, y), (y, x))):
                can = True
                break
        split += can
        too_big += changed
        assert can or not changed, (n, edges, x, y, a)
        if not can:
            assert abs(q[y][0]-q[x][0]) <= d*a
    return 1, len(pairs), count, split, too_big


if __name__ == "__main__":
    rng = Random(92746)
    totals = (0,)*5
    for n in (4, 6, 8):
        for j in range(75):
            base = {(i, i+1) for i in range(0, n, 2)}
            edges = [(u, v, rng.randrange(2+(j % 2)))
                     for u, v in combinations(range(n), 2)
                     if (u, v) in base or rng.random() < .48]
            # Make some full groups large but easy to split.
            if j % 4 == 0:
                edges = [(u, v, 1) for u, v in combinations(range(n), 2)]
                edges += [(i, i+1, 0) for i in range(0, n, 2)]
            vals = run(n, edges, rng)
            totals = tuple(a+b for a, b in zip(totals, vals))
    print("nontrivial graphs, basis directions, cycles, splits, excesses", totals)
