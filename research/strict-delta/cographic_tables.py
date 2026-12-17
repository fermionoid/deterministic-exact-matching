"""Cographic center from tu-feasibility.md. Python 3.10+, standard library.

Input blocks have two or three terminals. The tuple at a block with nodes
(v0, ..., vk-1) is (p[vj]-p[v(j-1)])_j, with indices taken cyclically.
The projection is exactly a coordinate box intersected with the zero-sum
plane. Labels are otherwise arbitrary. Supply potentials in a specified box
containing a representative of every required tension (for instance after
normalizing one root per connected component). Group and Block are imported
from graphic_tables. Do not use large instances for timing experiments.
"""
from itertools import combinations, product

from graphic_tables import Block, Group, components


def ramsey_cap(q, n):
    """A sufficient upper bound on the number of generators, capped at n.

    For 3-uniform colorings, greedily choose vertices, leaving all later
    vertices with a common color on each fixed pair of earlier ones.
    It suffices to select R_2(h;q)+1 vertices. The analogous selection for
    graph edges needs R_1(h;q)+1 vertices. Bound the initial reservoir
    backwards: choosing vertex j and imposing j-1 new color constraints
    requires 1 + q**(j-1) times the remaining requirement (1 added once).
    Use the one-color determinant-free case separately.
    """
    if q == 1:
        return 0
    # This routine needs only the elementary Ramsey bound for all groups.
    h = 6*q
    if n < h:
        return n
    # Need h homogeneous singletons after the last two stages.
    single = q*(h-1)+1
    if single >= n:
        return n
    pair = 1
    for _ in range(single):
        pair = 1 + q*pair
        if pair >= n:
            return n
    triple = 1
    for j in range(pair, 0, -1):
        if j-1 >= n.bit_length():
            return n
        triple = 1 + q**(j-1)*triple
        if triple >= n:
            return n
    return min(n, triple-1)


def solve_potentials(group, bounds, blocks, *, use_exchange=False):
    """Return label -> (potentials, labels). Ideals use implication closure."""
    if any(lo > hi for lo, hi in bounds):
        return {}
    true, false = 0, 1
    literals = [None, None]
    ids = {}
    arcs = []
    for v, (lo, hi) in enumerate(bounds):
        for t in range(lo+1, hi+1):
            ids[v, t] = len(literals)
            literals.append((v, t))
            if t > lo+1:
                arcs.append((ids[v, t], ids[v, t-1]))

    def atom(v, t):
        lo, hi = bounds[v]
        if t <= lo:
            return true
        if t > hi:
            return false
        return ids[v, t]

    def bound(v, u, c):
        # p[v] - p[u] <= c
        lo, hi = bounds[v]
        for t in range(lo, hi+1):
            arcs.append((atom(v, t), atom(u, t-c)))

    for b in blocks:
        if not b.table:
            return {}
        if use_exchange:
            b.check(group, group.all, len(bounds))
        assert 1 <= len(b.nodes) <= 3
        intervals = b.bounds()
        assert set(b.table) == {
            t for t in product(*(range(l, r+1) for l, r in intervals)) if sum(t) == 0}
        for j, (lo, hi) in enumerate(intervals):
            v, u = b.nodes[j], b.nodes[j-1]
            bound(v, u, hi)
            bound(u, v, -lo)
    comp, parts = components(len(literals), arcs)
    succ = [set() for _ in parts]
    for a, b in arcs:
        if comp[a] != comp[b]:
            succ[comp[a]].add(comp[b])
    down = [0]*len(parts)
    for v in reversed(range(len(parts))):
        down[v] = 1 << v
        for u in succ[v]:
            down[v] |= down[u]
    forced = down[comp[true]]
    impossible = 1 << comp[false]
    if forced & impossible:
        return {}
    candidates = [j for j in range(len(parts))
                  if not (forced >> j & 1) and not down[j] & impossible]
    output = {}
    cap = ramsey_cap(group.order, len(candidates))
    if use_exchange:
        cap = min(cap, 4*(group.order-1))
    for size in range(cap+1):
        for maximal in combinations(candidates, size):
            # Only antichains are irredundant sets of generators.
            if any(down[a] >> b & 1 for a, b in combinations(maximal, 2)):
                continue
            ideal = forced
            for u in maximal:
                ideal |= down[u]
            p = [lo for lo, hi in bounds]
            for (v, t), index in ids.items():
                if ideal >> comp[index] & 1:
                    p[v] += 1
            totals = {0: ()}
            for b in blocks:
                x = tuple(p[v]-p[b.nodes[j-1]] for j, v in enumerate(b.nodes))
                totals = {group.plus[a][z]: w+(z,)
                          for a, w in totals.items() for z in b.table[x]}
            for a, w in totals.items():
                output.setdefault(a, (tuple(p), w))
            if len(output) == group.order:
                return output
    return output


if __name__ == "__main__":
    g = Group(2, 2)
    b = Block((0, 1, 2), {(0, 0, 0): {0}, (0, 1, -1): {1},
                           (-1, 0, 1): {2}, (-1, 1, 0): {0, 3}})
    print(solve_potentials(g, [(0, 0), (0, 1), (0, 1)], [b]))
