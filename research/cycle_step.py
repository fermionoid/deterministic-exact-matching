"""Deterministic exact matching by endpoint search and alternating-cycle flips.

Vertices are 0,...,n-1. An edge is (u,v,red) with red in {0,1}.
exact(n, edges, r) is unconditional, with exponential worst-case time.
exact(n, edges, r, gains=S) assumes that every nonzero absolute change
on one alternating cycle is in S. With this promise it runs in polynomial
time when the normalized change in each additive component is bounded.
The caller is responsible for the promise. See additive-blocks.md.

A successful return is a frozenset of edges, including the empty matching for
n=0. None means no solution subject to the stated assumptions.
"""

from itertools import combinations
from math import gcd, lcm

import networkx as nx


def weight(matching):
    return sum(e[2] for e in matching)


def _edges(n, edges):
    clean = set()
    for u, v, c in edges:
        if not (0 <= u < n and 0 <= v < n and c in (0, 1)):
            raise ValueError("invalid vertex or color")
        if u != v:
            clean.add((min(u, v), max(u, v), int(c)))
    return tuple(sorted(clean))


def _extreme(n, edges, forced, direction):
    """Best completion. direction = +1 for minimum, -1 for maximum."""
    used = {v for e in forced for v in e[:2]}
    if len(used) != 2 * len(forced):
        return None
    graph = nx.Graph()
    graph.add_nodes_from(i for i in range(n) if i not in used)
    for u, v, c in edges:
        if u in used or v in used:
            continue
        score = 1 - c if direction == 1 else c
        if not graph.has_edge(u, v) or score > graph[u][v]["score"]:
            graph.add_edge(u, v, score=score, red=c)
    pairs = nx.max_weight_matching(graph, maxcardinality=True, weight="score")
    if 2 * len(pairs) != len(graph):
        return None
    return forced | frozenset((min(u, v), max(u, v), graph[u][v]["red"]) for u, v in pairs)


def increments(first, second):
    """Return each exchange cycle, including any parallel-edge two-cycle."""
    diff = first ^ second
    local = {}
    for e in sorted(diff):
        for u in e[:2]:
            local.setdefault(u, []).append(e)
    while diff:
        stack = [min(diff)]
        cycle = set()
        while stack:
            edge = stack.pop()
            if edge in cycle:
                continue
            cycle.add(edge)
            for v in edge[:2]:
                stack.extend(local[v])
        diff = diff.difference(cycle)
        gain = weight(cycle & second) - weight(cycle & first)
        yield gain, frozenset(cycle)


def interpolate(first, second, target):
    """Find target among the independent cycle flips of these two matchings."""
    need = target - weight(first)
    paths = {0: frozenset()}
    for change, cycle in increments(first, second):
        if need in paths:
            break
        if change:
            for old, chosen in list(paths.items()):
                if old + change not in paths:
                    paths[old + change] = chosen | cycle
    return first ^ paths[need] if need in paths else None


def _near(n, edges, start, direction, limit, accepts, allowed=None):
    """Search weights at distance <= limit on one side of the optimum."""
    origin = weight(start)
    bipartite = nx.is_bipartite(nx.Graph((u, v) for u, v, _ in edges))

    def children(forced, current, gap):
        used = {v for e in forced for v in e[:2]}
        candidates = [e for e in edges if used.isdisjoint(e[:2])]
        # A violated tight edge or odd cut gives a strict increase in gap.
        # For a pair it suffices that at least one edge is outside current.
        for size in ((1,) if bipartite else (1, 2)):
            for picked in combinations(candidates, size):
                if current.issuperset(picked):
                    continue
                new = forced.union(picked)
                trial = _extreme(n, edges, new, direction)
                if trial is not None:
                    next_gap = direction * (weight(trial) - origin)
                    if gap < next_gap <= limit:
                        if allowed is not None and any(
                            d and abs(d) not in allowed for d, _ in increments(start, trial)
                        ):
                            continue
                        yield new, trial, next_gap

    # Depth first, without a Python recursion limit or an exponential cache.
    stack = [iter([(frozenset(), start, 0)])]
    while stack:
        item = next(stack[-1], None)
        if item is None:
            stack.pop()
            continue
        forced, current, gap = item
        if accepts(weight(current)):
            return current
        if gap < limit:
            stack.append(children(forced, current, gap))
    return None


def additive_blocks(gains):
    """Connect the entries of every positive relation a + b = c."""
    gains = set(gains)
    graph = nx.Graph()
    graph.add_nodes_from(sorted(gains))
    for a in sorted(gains):
        for b in sorted(gains):
            if a + b in gains:
                graph.add_edge(a, a + b)
                graph.add_edge(b, a + b)
    return tuple(frozenset(group) for group in nx.connected_components(graph))


def replace_block(first, second, block):
    """Keep first except for the coordinate belonging to block."""
    chosen = frozenset()
    for delta, cycle in increments(first, second):
        if abs(delta) in block:
            chosen = chosen | cycle
    return first ^ chosen


def _single_block(n, edges, low, high, block, ceiling, offset):
    """Realize one coordinate, keeping all others at their global minima."""
    base = weight(low)
    top = replace_block(low, high, block)
    direct = interpolate(low, top, base + offset)
    if direct is not None:
        return direct
    stride = lcm(*block)
    radius = sum(stride - d for d in block)
    if ceiling - offset < offset and ceiling - offset <= radius:
        result = _near(n, edges, high, -1, ceiling - offset,
                       lambda x: weight(high) - x == ceiling - offset, block)
        return None if result is None else replace_block(low, result, block)
    if offset <= radius:
        return _near(n, edges, low, 1, offset, lambda x: x == base + offset, block)
    current = _near(n, edges, low, 1, radius,
                    lambda x: (base + offset - x) % stride == 0, block)
    if current is None:
        return None
    while weight(current) < base + offset:
        # Compare with the global maximum, so all gains are nonnegative.
        endpoint = replace_block(current, high, block)
        nxt = interpolate(current, endpoint, weight(current) + stride)
        if nxt is None:
            raise ValueError("the supplied cycle-change bound failed")
        current = nxt
    return current


def _block_search(n, edges, low, high, blocks, goal):
    active = []
    for block in blocks:
        ceiling = weight(replace_block(low, high, block)) - weight(low)
        if ceiling:
            active.append((block, ceiling))
    if sum(limit for _, limit in active) != weight(high) - weight(low):
        raise ValueError("observed gains missing from the supplied set")
    remaining = weight(high) - weight(low)
    solutions = {0: low}
    for block, limit in active:
        remaining -= limit
        step = gcd(*block)
        cache, updated = {}, {}
        for previous, old in solutions.items():
            lower = max(0, goal - remaining - previous)
            upper = min(limit, goal - previous)
            first = lower + (-lower % step)
            for x in range(first, upper + 1, step):
                if previous + x in updated:
                    continue
                if x not in cache:
                    cache[x] = _single_block(n, edges, low, high, block, limit, x)
                if cache[x] is None:
                    continue
                combined = replace_block(old, cache[x], block)
                if weight(combined) != weight(low) + previous + x:
                    raise ValueError("inconsistent cycle-change promise")
                updated[previous + x] = combined
        if not updated:
            return None
        solutions = updated
    return solutions.get(goal)


def exact(n, edges, r, gains=None):
    """See the module docstring for the distinction between the two modes."""
    if not isinstance(n, int) or n < 0 or not isinstance(r, int):
        raise ValueError("n must be a nonnegative integer and r an integer")
    edges = _edges(n, edges)
    if n % 2 or not 0 <= r <= n // 2:
        return None
    low = _extreme(n, edges, frozenset(), 1)
    if low is None or weight(low) > r:
        return None
    high = _extreme(n, edges, frozenset(), -1)
    a, b = weight(low), weight(high)
    if b < r:
        return None
    direct = interpolate(low, high, r)
    if direct is not None:
        return direct

    def ordinary_search():
        if r - a <= b - r:
            return _near(n, edges, low, 1, r - a, lambda x: x == r)
        return _near(n, edges, high, -1, b - r, lambda x: x == r)

    if gains is None:
        return ordinary_search()
    changes = set(gains)
    if not changes or any(not isinstance(d, int) or d <= 0 for d in changes):
        raise ValueError("supply a nonempty set of positive integer changes")
    blocks = additive_blocks(changes)
    if all(len(block) == 1 for block in blocks):
        return None  # The initial subset-sum computation was complete.
    return _block_search(n, edges, low, high, blocks, r - a)
