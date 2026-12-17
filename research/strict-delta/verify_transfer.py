"""Differential checks for graphic_tables.py. Standard library, Python 3.10+.

Examples:
    python3 -B verify_transfer.py
    python3 -B verify_transfer.py --first 0 --count 64 --cases 200
The larger option exercises 12,800 deterministic small instances. No network.
"""
import argparse
from collections import Counter, defaultdict
from itertools import product
import json
from math import prod
from random import Random

from graphic_tables import Block, Group, Solver


GROUPS = [(2,), (3,), (4,), (2, 2), (5,), (6,), (2, 3), (2, 2, 2),
          (7,), (2, 4), (3, 3), (10,), (2, 5), (2, 2, 3), (12,), (2, 7)]


def add_vectors(g, values):
    # Independent coordinatewise sum; the candidate solver uses index tables.
    return g.code[tuple(sum(g.tuples[v][i] for v in values) % m
                        for i, m in enumerate(g.moduli))]


def evaluate(g, blocks, demand, choices):
    tally = [0]*len(demand)
    labels = []
    assert len(blocks) == len(choices)
    for block, (position, a) in zip(blocks, choices):
        assert a in block.table[position]
        labels.append(a)
        for node, flow in zip(block.nodes, position):
            tally[node] += flow
    if tuple(tally) == demand:
        return add_vectors(g, labels)
    return None


def enumerate_exact(g, blocks, demand):
    lists = [[(position, a) for position, labels in b.table.items() for a in labels]
             for b in blocks]
    answer = set()
    for choices in product(*lists):
        value = evaluate(g, blocks, demand, choices)
        if value is not None:
            answer.add(value)
    return answer, prod(map(len, lists))


def flow_table(g, rng, nodes):
    """Project a small integral network with values read at its boundary."""
    k = len(nodes)
    ports = defaultdict(set)
    # Each hidden unit sends one unit along a choice of terminal pairs.
    arcs = []
    for _ in range(rng.randint(1, 3)):
        tail, head = rng.sample(range(k), 2)
        arcs.append((tail, head, rng.randrange(g.order)))
    for bits in product((0, 1), repeat=len(arcs)):
        position = [0]*k
        gains = []
        for take, (s, t, a) in zip(bits, arcs):
            if take:
                position[s] -= 1
                position[t] += 1
                gains.append(a)
        ports[tuple(position)].add(add_vectors(g, gains))
    return dict(ports)


def tension_table(g, rng):
    """Three terminal differences and one hidden potential (cographic)."""
    W = [rng.randrange(g.order) for _ in range(3)]
    out = defaultdict(set)
    width = rng.choice([1, 2])
    for a, b, h in product(range(-width, width+1), repeat=3):
        if max(abs(a-b), abs(a-h), abs(b-h)) <= width:
            pos = (a-b, b, -a)
            out[pos].add(g.dot(W, (a, b, h)))
    return dict(out)


def random_block(g, rng, n):
    k = rng.choice([2, 2, 3, 3, 3])
    nodes = tuple(rng.randrange(n) for _ in range(k))
    option = rng.randrange(6)
    if option == 0 and k == 3:
        raw = tension_table(g, rng)
    elif option == 1 and k == 3:
        # At a fixed reference, a two-step path may have a second direct label.
        a, b, c = (rng.randrange(g.order) for _ in range(3))
        raw = {(0, 0, 0): {0}, (-1, 1, 0): {a}, (0, -1, 1): {b},
               (-1, 0, 1): {g.plus[a][b], c}}
    elif option <= 3:
        raw = flow_table(g, rng, nodes)
    else:
        # A box with a linear part, optionally enriched by the same set everywhere.
        lo = [-rng.randrange(2) for _ in nodes]
        hi = [rng.randrange(2) for _ in nodes]
        weights = [rng.randrange(g.order) for _ in nodes]
        extra = {0} if rng.randrange(3) else {0, rng.randrange(g.order)}
        raw = {p: g.addsets(extra, {g.dot(weights, p)})
               for p in product(*(range(a, b+1) for a, b in zip(lo, hi))) if not sum(p)}
    shift = tuple(rng.randrange(-1, 2) for _ in nodes)
    offset = rng.randrange(g.order)
    return Block(nodes, {tuple(x+y for x, y in zip(t, shift)): g.addsets({offset}, A)
                         for t, A in raw.items()})


def generate(g, rng):
    n = rng.choice([2, 3, 4, 5])
    blocks = []
    work = 1
    for _ in range(rng.randint(2, 6)):
        block = random_block(g, rng, n)
        size = sum(len(A) for A in block.table.values())
        if work*size > 3500 and len(blocks) >= 2:
            break
        work *= size
        blocks.append(block)
    demands = [0]*n
    for block in blocks:
        position = rng.choice(list(block.table))
        for v, d in zip(block.nodes, position):
            demands[v] += d
    if rng.random() < .25:
        a, b = rng.sample(range(n), 2)
        demands[a] -= 1
        demands[b] += 1
    return blocks, tuple(demands)


def check_case(g, blocks, demand, stats, audit):
    for block in blocks:
        block.check(g, g.all, len(demand))
    expected, total = enumerate_exact(g, blocks, demand)
    solver = Solver(g, audit=audit)
    # Test a deliberately insufficient budget and a guaranteed adequate budget.
    upper = solver.upper(blocks, demand, 0)
    assert expected <= upper, (expected, upper)
    complete = solver.upper(blocks, demand, len(blocks))
    assert expected == complete, (expected, complete)
    found = solver.solve(blocks, demand)
    assert expected == set(found), (expected, found)
    for value, assignment in found.items():
        assert evaluate(g, blocks, demand, assignment) == value
    for name, number in solver.stats.items():
        if name in ("depth", "budget"):
            stats[name] = max(stats[name], number)
        else:
            stats[name] += number
    stats["cases"] += 1
    stats["joint_assignments"] += total
    stats["infeasible"] += int(not expected)
    stats["full_spectrum"] += int(len(expected) == g.order)
    stats["witnesses"] += len(expected)
    stats["strict_superset"] += int(expected < upper)


def run(seed, cases):
    group = Group(*GROUPS[seed % len(GROUPS)])
    rng = Random(3286801+seed)
    stats = Counter()
    for i in range(cases):
        blocks, demand = generate(group, rng)
        try:
            check_case(group, blocks, demand, stats, i % 31 == 0)
        except Exception:
            print("Failure", seed, i, group.moduli, blocks, demand, flush=True)
            raise
    return dict(stats)


def aggregate(results):
    data = Counter()
    for r in results:
        for key, count in r.items():
            if key in ("depth", "budget"):
                data[key] = max(data[key], count)
            else:
                data[key] += count
    return dict(data)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--first", type=int, default=0)
    parser.add_argument("--count", type=int, default=4)
    parser.add_argument("--cases", type=int, default=8)
    args = parser.parse_args()
    output = aggregate(run(s, args.cases) for s in range(args.first, args.first+args.count))
    print(json.dumps(output, sort_keys=True))
