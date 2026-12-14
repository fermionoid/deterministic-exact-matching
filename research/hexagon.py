"""Exact Matching with absolute single-cycle gains in {a, b, a+b}.

Vertices 0,...,n-1, edge triples (u,v,integer weight). Integer weights may
be negative. This code trusts the promise. The unbounded-parameter search
can be exponential. See hexagon.md for the decision and witness reductions.
"""

from itertools import combinations
from math import gcd

import networkx as nx

from cycle_step import increments, weight


def _parameters(a, b):
    if not isinstance(a, int) or not isinstance(b, int) or not 0 < a < b or b == 2*a:
        raise ValueError("Require positive integers a < b with b != 2a.")


def _input(n, edges):
    if not isinstance(n, int) or n < 0:
        raise ValueError("Invalid vertex count.")
    clean = set()
    for u, v, z in edges:
        if not (isinstance(u, int) and isinstance(v, int)
                and 0 <= u < n and 0 <= v < n and isinstance(z, int)):
            raise ValueError("Invalid vertex or nonintegral weight.")
        if u != v:
            clean.add((min(u, v), max(u, v), z))
    return sorted(clean)


def _completion(n, edges, forced, sense):
    """Minimize sense times weight among completions, preserving parallel edges."""
    used = {v for e in forced for v in e[:2]}
    if len(used) != 2*len(forced):
        return None
    graph = nx.Graph()
    graph.add_nodes_from(i for i in range(n) if i not in used)
    for u, v, z in edges:
        if u in used or v in used:
            continue
        if not graph.has_edge(u, v) or graph[u][v]["score"] < -sense*z:
            graph.add_edge(u, v, score=-sense*z, label=z)
    pairs = nx.max_weight_matching(graph, maxcardinality=True, weight="score")
    if 2*len(pairs) != len(graph):
        return None
    return forced.union((min(u, v), max(u, v), graph[u][v]["label"]) for u, v in pairs)


def coordinates(low, other, a, b):
    """Coordinates relative to any minimum-weight perfect matching."""
    _parameters(a, b)
    x = y = 0
    for gain, _ in increments(low, other):
        if gain not in (0, a, b, a+b):
            raise ValueError("Encountered a gain outside the promise or an invalid minimum.")
        x += int(gain in (a, a+b))
        y += int(gain in (b, a+b))
    return x, y


def strip_queries(offset, u, v, a, b):
    """Return (x,y,signed distance) for at most two relevant diagonals."""
    _parameters(a, b)
    if not 0 <= offset <= a*u + b*v:
        return []
    g = gcd(a, b)
    if offset % g:
        return []
    step = b//g
    x0 = offset//g * pow(a//g, -1, step) % step
    k0, k1 = min(0, u-v), max(0, u-v)
    closest = {}
    for x in range(x0, min(u, offset//a)+1, step):
        y = (offset - a*x)//b
        if y > v:
            continue
        d = x-y
        if k0 <= d <= k1:
            return [(x, y, 0)]
        side = 1 if d > k1 else -1
        h = d - (k1 if side == 1 else k0)
        if side not in closest or abs(h) < abs(closest[side][2]):
            closest[side] = (x, y, h)
    return sorted(closest.values(), key=lambda t: abs(t[2]))


def _axis(n, edges, start, sense, unit, depth):
    """Move depth steps from an extreme, keeping the other coordinate fixed."""
    if depth == 0:
        return start
    # Advancing by forced edges strictly improves one coordinate. Drop
    # branches that have already changed the coordinate required to stay fixed.
    def children(forced, current, level):
        free = {v for e in forced for v in e[:2]}
        choices = [e for e in edges if free.isdisjoint(e[:2])]
        for size in (1, 2):
            for pick in combinations(choices, size):
                if current.issuperset(pick):
                    continue
                fixed = forced.union(pick)
                trial = _completion(n, edges, fixed, sense)
                if trial is None:
                    continue
                gains = [sense*g for g, _ in increments(start, trial) if g]
                if any(g != unit for g in gains) or len(gains) <= level:
                    continue
                if len(gains) >= depth:
                    # A longer pure move also suffices, even without the pins.
                    yield fixed, _select(start, trial, sense*unit, depth), depth
                else:
                    yield fixed, trial, len(gains)

    stack = [children(frozenset(), start, 0)]
    while stack:
        item = next(stack[-1], None)
        if item is None:
            stack.pop()
            continue
        fixed, trial, level = item
        if level == depth:
            return trial
        stack.append(children(fixed, trial, level))
    return None


def _select(start, end, delta, count):
    if not count:
        return start
    answer = start
    for gain, cycle in increments(start, end):
        if gain == delta:
            answer ^= cycle
            count -= 1
            if not count:
                return answer
    raise ValueError("Insufficient independent flips. Check the promise and witnesses.")


def realize(low, high, u, v, a, b, x, y, extra=None):
    """Realize (x,y) given witnesses at 0, (u,v) and beyond the required diagonal.

    For d=x-y above max(0,u-v), extra must have X-Y >= d. Below min(0,u-v)
    it must have X-Y <= d. No extra witness is needed in the middle strip.
    """
    _parameters(a, b)
    d = x-y
    if not (0 <= x <= u and 0 <= y <= v):
        raise ValueError("Target outside bounding rectangle.")
    if min(0, u-v) <= d <= max(0, u-v):
        left, right = high, low
    elif extra is not None:
        left = right = extra
    else:
        raise ValueError("A witness beyond this diagonal is needed.")
    bottom = _select(low, left, a if d >= 0 else b, abs(d))
    top = _select(high, right, -b if d >= u-v else -a, abs(d-(u-v)))
    # Each required diagonal step is a positive joint move or two independent
    # positive axial moves. Discard all opposite moves.
    choices = {a: [], b: [], a+b: []}
    for gain, cycle in increments(bottom, top):
        if gain in choices:
            choices[gain].append(cycle)
    pairs = choices[a+b] + [p | q for p, q in zip(choices[a], choices[b])]
    steps = min(x, y)
    if len(pairs) < steps:
        raise ValueError("Insufficient diagonal steps. Check the promise and witnesses.")
    for pair in pairs[:steps]:
        bottom ^= pair
    if coordinates(low, bottom, a, b) != (x, y):
        raise ValueError("Inconsistent coordinates. Check the promise and witnesses.")
    return bottom


def solve(n, edges, target, a, b):
    """Return a perfect matching of the target weight, or None under the promise."""
    _parameters(a, b)
    if not isinstance(target, int):
        raise ValueError("The target must be an integer.")
    edges = _input(n, edges)
    low = _completion(n, edges, frozenset(), 1)
    if low is None:
        return None
    high = _completion(n, edges, frozenset(), -1)
    u, v = coordinates(low, high, a, b)
    for x, y, h in strip_queries(target-weight(low), u, v, a, b):
        extra = None
        if h:
            # A positive h asks for more X-Y, a negative h for less.
            from_low = (u-v)*h <= 0
            start = low if from_low else high
            unit = a if (h > 0) == from_low else b
            extra = _axis(n, edges, start, 1 if from_low else -1, unit, abs(h))
            if extra is None:
                continue
        answer = realize(low, high, u, v, a, b, x, y, extra)
        if weight(answer) != target:
            raise ValueError("Invalid gain promise or arithmetic error.")
        return answer
    return None
