"""Finite checks of the exchange-based ideal bound and the pinned-label claim.

This verifies the structural step of conditional-optimization.md, not an LP
price solver. The first n vertices are Boolean potentials, the last is fixed
at zero. Randomly generated local sets arise by eliminating a common hidden
potential from a system of difference constraints.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random
import argparse
import json

from graphic_tables import Block, Group
from cographic_tables import solve_potentials

GROUPS = ((2,), (3,), (2, 2), (4,), (5,), (6,), (2, 3), (2, 4))


def make_ternary(g, nodes, rng):
    # max(p) <= h <= min(p)+1. The label is translation invariant.
    weights = tuple(rng.randrange(g.order) for _ in range(3))
    out = defaultdict(set)
    for p in product(range(2), repeat=3):
        w = tuple(p[i]-p[i-1] for i in range(3))
        for h in range(max(p), min(p)+2):
            a = g.dot(weights, (p[1]-p[0], p[2]-p[0], h-p[0]))
            out[w].add(a)
    return Block(nodes, dict(out))


def selected(g, blocks, value, pinned=None):
    labels = {0: ()}
    for i, b in enumerate(blocks):
        pos = tuple(value[v]-value[b.nodes[j-1]] for j, v in enumerate(b.nodes))
        if pos not in b.table:
            return {}
        if pinned is not None and i in pinned:
            if pinned[i][0] != pos:
                return {}
            opts = [pinned[i][1]]
        else:
            opts = b.table[pos]
        labels = {g.plus[a][z]: seq+((pos, z),) for a, seq in labels.items() for z in opts}
    return labels


def hits(items, n, cap):
    for k in range(min(n, cap)+1):
        for sub in combinations(range(n), k):
            mask = sum(1 << j for j in sub)
            if all(mask & x for x in items):
                return mask
    raise AssertionError("expected bounded transversal")


def check(g, n, rng, stats, mode):
    # Sometimes deliberately concentrate labels in a proper subgroup.
    if mode in (0, 4, 5):
        pool = [0]
    elif mode in (1, 2):
        pool = list(g.generated([1]))
    else:
        pool = list(g.all)
    blocks = [Block((n, i), {(0, 0): {0}, (-1, 1): {rng.choice(pool)}}) for i in range(n)]
    if mode > 0:
        for _ in range(1 if mode >= 4 else rng.randrange(1, 5)):
            b = make_ternary(g, tuple(rng.sample(range(n+1), 3)), rng)
            if mode in (1, 2):
                # Use a group endomorphism, which preserves exchange.
                b.table = {w: {g.scale[2 % g.order][a] for a in S} for w, S in b.table.items()}
            blocks.append(b)
    if mode == 5:
        blocks[rng.randrange(n)].table[(-1, 1)] = {1}
    implications = []
    if mode % 2 == 0 and mode:
        for u, v in combinations(range(n), 2):
            if rng.random() < 0.12:
                blocks.append(Block((u, v), {(0, 0): {0}, (-1, 1): {0}}))
                implications.append((u, v))  # p[u] <= p[v]
    for b in blocks:
        b.check(g, g.all, n+1)
    masks = {}
    output = set()
    least = {}
    max_size = 0
    for mask in range(1 << n):
        v = tuple((mask >> i) & 1 for i in range(n))+(0,)
        options = selected(g, blocks, v)
        if not options:
            continue
        masks[mask] = v
        size = mask.bit_count()-len({j for i, j in implications if v[i]})
        max_size = max(max_size, size)
        for a in options:
            if a not in least or size < least[a][0]:
                least[a] = (size, mask, options[a])
            output.add(a)
    cap = 4*(g.order-1)
    assert all(s <= cap for s, _, _ in least.values())
    ans = solve_potentials(g, [(0, 1)]*n+[(0, 0)], blocks, use_exchange=True)
    assert set(ans) == output
    for a, (v, gains) in ans.items():
        z = 0
        for b, gain in zip(blocks, gains, strict=True):
            w = tuple(v[u]-v[b.nodes[j-1]] for j, u in enumerate(b.nodes))
            assert gain in b.table[w]
            z = g.plus[z][gain]
        assert z == a
    stats["cases"] += 1
    stats["positions"] += 1 << n
    stats["cap_excludes_ideal"] += int(max_size > cap)
    stats["witnesses"] += len(output)
    stats["full"] += int(len(output) == g.order)

    # Check every eligible total using one independently chosen reference.
    for a in sorted(output):
        if any(g.addsets({a}, g.generated([z])) <= output for z in g.all if z):
            continue
        for ref in rng.sample(sorted(masks), min(10, len(masks))):
            row = selected(g, blocks, masks[ref])
            if a in row:
                witness = row[a]
                break
        else:
            _, ref, witness = least[a]
        pins = {i: pair for i, pair in enumerate(witness) if len(blocks[i].table[pair[0]]) > 1}
        assert len(pins) <= g.order-2
        diffs = []
        pos, neg = [], []
        for mask, v in masks.items():
            options = selected(g, blocks, v, pins)
            if options and set(options) != {a}:
                diffs.append(mask ^ ref)
                if mask & ref == ref:
                    pos.append(mask ^ ref)
                if mask & ref == mask:
                    neg.append(mask ^ ref)
        Z = hits(pos, n, g.order-2) | hits(neg, n, g.order-2)
        assert all(d & Z for d in diffs)
        stats["references"] += 1
        stats["with_pins"] += int(bool(pins))
        stats["with_both_signs"] += int(bool(pos and neg))


def run(seed, cases):
    stats = Counter()
    g = Group(*GROUPS[seed % len(GROUPS)])
    rng = Random(1990701+seed)
    for i in range(cases):
        n = rng.randrange(6, 11)
        check(g, n, rng, stats, i % 6)
    return dict(stats)


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--count", type=int, default=3)
    cli.add_argument("--cases", type=int, default=2)
    args = cli.parse_args()
    stats = Counter()
    for s in range(args.count):
        stats.update(run(s, args.cases))
    print(json.dumps(dict(stats), sort_keys=True))
