"""Two-way check of a K5 / dual-K3,3 triangle gluing.

Python 3.10+, only the standard library and companion modules. This tests
one specified decomposition in both orientations. It is not a recognizer
for arbitrary regular matroids.
"""
import argparse
from collections import Counter, defaultdict
from itertools import combinations, product
import json
from random import Random

from graphic_tables import Block, Group, Solver
from cographic_tables import solve_potentials
from verify_transfer import GROUPS, add_vectors, evaluate

EDGES = tuple((i, j) for i in range(5) for j in range(max(3, i+1), 5))
assert len(EDGES) == 7


def incidence(x):
    values = [0]*5
    for (a, b), amount in zip(EDGES, x, strict=True):
        values[a] -= amount
        values[b] += amount
    return tuple(values)


def chord(z):
    # Row 1 gives the three right-hand potentials, modulo a shift.
    return tuple(z[i]-z[(i-1) % 3] for i in range(3))


def raw(z):
    """Four incidence equations and two equations of tension consistency."""
    x, y = z[:7], z[7:]
    d = incidence(x)
    t = chord(y)
    return (d[0]+t[0], d[1]+t[1], d[2]+t[2], d[3],
            y[4]-y[3]-y[1]+y[0], y[5]-y[3]-y[2]+y[0])


def determinant(rows):
    a = [list(row) for row in rows]
    prev, sign = 1, 1
    for j in range(len(a)-1):
        if not a[j][j]:
            k = next((k for k in range(j+1, len(a)) if a[k][j]), None)
            if k is None:
                return 0
            a[j], a[k] = a[k], a[j]
            sign *= -1
        for i in range(j+1, len(a)):
            for h in range(j+1, len(a)):
                value = a[j][j]*a[i][h]-a[i][j]*a[j][h]
                assert value % prev == 0
                a[i][h] = value//prev
        prev = a[j][j]
    return sign*a[-1][-1]


def matrix_check():
    cols = tuple(raw(tuple(int(i == j) for i in range(13))) for j in range(13))
    minors = Counter(determinant(c) for c in combinations(cols, 6))
    assert set(minors) == {-1, 0, 1}
    cycles = []
    for support in range(1, 1 << 13):
        if all(not (sum(row[i] for i in range(13) if support >> i & 1) % 2)
               for row in zip(*cols)):
            cycles.append(support)
    circuits = [x for x in cycles if all(y == x or x & y != y for y in cycles)]
    check = Counter()
    for x in circuits:
        J = [j for j in range(13) if x >> j & 1]
        signed = []
        for rest in product((-1, 1), repeat=len(J)-1):
            z = [0]*13
            for j, v in zip(J, (1,)+rest):
                z[j] = v
            if not any(raw(z)):
                signed.append(chord(z[7:]))
        assert len(signed) == 1
        a = sorted(signed[0])
        if J[0] < 7 <= J[-1]:
            assert a == [-1, 0, 1]
            check["crossing_circuits"] += 1
        else:
            assert a == [0, 0, 0]
            check["side_circuits"] += 1
    return {"minors": dict(minors), "binary_nonzero_cycles": len(cycles), **check}


def mlabel(g, z, label):
    return g.code[tuple(sum(x*g.tuples[w][j] for x, w in zip(z, label)) % m
                        for j, m in enumerate(g.moduli))]


def choices(box):
    return product(*(range(lo, hi+1) for lo, hi in box))


def trial(g, rng, stats):
    box = [rng.choice([(-1, 0), (0, 1)]) for _ in range(13)]
    weight = [rng.randrange(g.order) for _ in box]
    exact = set()
    raw_count = 0
    # No use of port tables or subgroup logic in this ground-truth loop.
    for z in choices(box):
        if not any(raw(z)):
            exact.add(mlabel(g, z, weight))
            raw_count += 1
    bound = g.order-1
    cographic_child = defaultdict(set)
    right = {}
    for y in choices(box[7:]):
        # Potential at B0 = 0. Check all K3,3-real values explicitly.
        potential = (-y[0], -y[3], 0, y[1]-y[0], y[2]-y[0])
        if tuple(potential[2+j]-potential[i] for i in range(2) for j in range(3)) != y:
            continue
        w = tuple(potential[j+2]-potential[2+(j-1) % 3] for j in range(3))
        if max(map(abs, w)) <= bound:
            a = mlabel(g, y, weight[7:])
            cographic_child[w].add(a)
            right[w, a] = y
    blocks = [Block((0, 1, 2), dict(cographic_child))]
    for edge, interval, label in zip(EDGES, box[:7], weight[:7]):
        blocks.append(Block(edge, {(-u, u): {g.scale[u % g.order][label]}
                                   for u in range(interval[0], interval[1]+1)}))
    for b in blocks:
        b.check(g, g.all, 5)
    demand = (0,)*5
    solved = Solver(g).solve(blocks, demand)
    assert set(solved) == exact
    for a, selected in solved.items():
        assert evaluate(g, blocks, demand, selected) == a
        z = tuple(t[1] for t, _ in selected[1:])+right[selected[0]]
        assert not any(raw(z)) and mlabel(g, z, weight) == a

    # Now make the K5 side the child and solve at the cographic center.
    graphic_child = defaultdict(set)
    left = {}
    for x in choices(box[:7]):
        values = incidence(x)
        if values[3] or values[4]:
            continue
        w = tuple(-k for k in values[:3])
        if max(map(abs, w)) <= bound:
            a = mlabel(g, x, weight[:7])
            graphic_child[w].add(a)
            left[w, a] = x
    blocks = [Block((2, 3, 4), dict(graphic_child))]
    for i, j in product(range(2), range(3)):
        idx = 7+3*i+j
        interval = box[idx]
        blocks.append(Block((i, j+2), {(-u, u): {g.scale[u % g.order][weight[idx]]}
                                       for u in range(interval[0], interval[1]+1)}))
    for b in blocks:
        b.check(g, g.all, 5)
    solved2 = solve_potentials(g, [(-1, 1), (-1, 1), (0, 0), (-2, 2), (-2, 2)], blocks)
    fast = solve_potentials(g, [(-1, 1), (-1, 1), (0, 0), (-2, 2), (-2, 2)],
                            blocks, use_exchange=True)
    assert set(fast) == set(solved2) == exact
    for a, (p, labels) in solved2.items():
        w = tuple(p[j+2]-p[2+(j-1) % 3] for j in range(3))
        x = left[w, labels[0]]
        y = tuple(p[2+j]-p[i] for i in range(2) for j in range(3))
        assert all(l <= v <= h for (l, h), v in zip(box, x+y))
        assert not any(raw(x+y)) and mlabel(g, x+y, weight) == add_vectors(g, labels) == a
    stats["trials"] += 1
    stats["raw_assignments"] += 1 << 13
    stats["raw_feasible"] += raw_count
    stats["checked_witnesses"] += 2*len(exact)
    stats["full_spectrum"] += int(len(exact) == g.order)
    stats["nonlinear_entries"] += sum(len(A) > 1 for table in (graphic_child, cographic_child)
                                      for A in table.values())


def run(seed, cases):
    g = Group(*GROUPS[seed % len(GROUPS)])
    rng = Random(seed+731561)
    stats = Counter()
    for i in range(cases):
        try:
            trial(g, rng, stats)
        except Exception:
            print("failure", seed, i, flush=True)
            raise
    return dict(stats)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--count", type=int, default=4)
    parser.add_argument("--cases", type=int, default=1)
    args = parser.parse_args()
    stats = Counter()
    for seed in range(args.count):
        stats.update(run(seed, args.cases))
    print(json.dumps({"matrix": matrix_check(), "trial_stats": dict(stats)}, sort_keys=True))
