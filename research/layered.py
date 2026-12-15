"""One extra row and column at a prescribed cost. See layered.md.

Research draft, awaiting independent review. Mandatory rows and columns
are numbered 0..n-1 on each side. Optional rows use n..n+s-1, optional
columns n..n+t-1. Cover all mandatory vertices and exactly one optional
vertex on each side. Inputs are (row, column, nonnegative cost) triples.

An answer "cut" is inconclusive, even if the cut is empty. It covers
exact-cost walks in the graph contracted along a zero-cost base matching.
A matching might also spend part of its budget on disjoint cycles.
"""
from collections import defaultdict
from dataclasses import dataclass
from typing import NamedTuple

import networkx as nx

from mod3 import _matching
from reroute import select


class Step(NamedTuple):
    u: int
    v: int
    cost: int
    index: int


@dataclass(frozen=True)
class Answer:
    status: str
    base: tuple[int, ...]
    flow: int
    cut: tuple[tuple[int, int], ...]
    witness: tuple[int, ...] | None


def threshold(d):
    """This many layer-disjoint walks in the residual graph suffice."""
    if not isinstance(d, int) or d < 0:
        raise ValueError("nonnegative integer cost required")
    if d == 0:
        return 1
    if d == 1:
        return 2
    # Stronger pivot bound in walks.md. The earlier list proof is still valid.
    return 1 + d*(d+1)**3*(d+2)//12


def contract(n, s, t, edges):
    """Return a zero-cost base matching and the residual arcs.

    The internal cell of an edge of the base is named by its row. Optional
    rows are sources n..n+s-1. Optional columns are sinks n+s..n+s+t-1.
    """
    if any(not isinstance(x, int) or x < 0 for x in (n, s, t)):
        raise ValueError("nonnegative integer sizes required")
    zero = {}
    for i, (a, b, w) in enumerate(edges):
        if (any(not isinstance(x, int) for x in (a, b, w))
                or not 0 <= a < n+s or not 0 <= b < n+t or w < 0):
            raise ValueError("invalid edge")
        if a < n and b < n and w == 0:
            zero.setdefault((a, b), i)
    perm = _matching(n, zero)
    if perm is None:
        raise ValueError("no zero-cost base matching")
    inv = {b: a for a, b in enumerate(perm)}
    base = tuple(zero[i, j] for i, j in enumerate(perm))
    steps = tuple(Step(a, inv.get(b, b+s), w, i) for i, (a, b, w) in enumerate(edges))
    return base, steps


def layered_flow(n, s, t, steps, d, *, levels=None):
    """Integral packing and cut to layer d, or to the listed terminal levels."""
    levels = (d,) if levels is None else tuple(sorted(set(levels)))
    if any(not 0 <= level <= d for level in levels):
        raise ValueError("invalid sink level")
    size = n+s+t
    count = (d+1)*size
    source, sink = 2*count, 2*count+1
    g = nx.DiGraph()
    g.add_nodes_from([source, sink])
    big = count+1
    for a in range(count):
        g.add_edge(2*a, 2*a+1, capacity=1)
    for u in range(n, n+s):
        g.add_edge(source, 2*u, capacity=big)
    for v in range(n+s, size):
        for level in levels:
            g.add_edge(2*(level*size+v)+1, sink, capacity=big)
    for e in steps:
        if e.u == e.v and not e.cost:
            continue
        for j in range(d-e.cost+1):
            a, b = j*size+e.u, (j+e.cost)*size+e.v
            g.add_edge(2*a+1, 2*b, capacity=big, arc=e)
    residual = nx.algorithms.flow.edmonds_karp(g, source, sink)
    # Forward graph arcs have no antiparallel mate because zero loops are
    # omitted. All interior vertices have capacity one.
    walks = []
    for a, data in residual[source].items():
        if data["flow"] <= 0:
            continue
        w = []
        while True:
            b, = [j for j in g[a+1] if residual[a+1][j]["flow"] > 0]
            if b == sink:
                break
            w.append(g[a+1][b]["arc"])
            a = b
        walks.append(tuple(w))
    seen, todo = {source}, [source]
    while todo:
        u = todo.pop()
        for v, data in residual[u].items():
            if data["flow"] < data["capacity"] and v not in seen:
                seen.add(v)
                todo.append(v)
    cut = tuple((a % size, a//size) for a in range(count)
                if 2*a in seen and 2*a+1 not in seen)
    if len(cut) != len(walks) or sink in seen:
        raise AssertionError("flow and cut differ")
    return walks, cut


def split(walk):
    """Erase each cycle on its first repeat. Return path first, then cycles."""
    if not walk:
        raise ValueError("expected a nonempty walk")
    path, cycles, where = [], [], {walk[0].u: 0}
    end = walk[0].u
    for e in walk:
        if e.u != end:
            raise ValueError("nonconsecutive arcs")
        end = e.v
        path.append(e)
        if end not in where:
            where[end] = len(path)
            continue
        j = where[end]
        cycle = tuple(path[j:])
        for a in cycle[1:]:
            del where[a.u]
        del path[j:]
        if any(a.cost for a in cycle):
            cycles.append(cycle)
    if not path:
        raise ValueError("expected distinct terminals")
    return (tuple(path), *cycles)


def pieces(part):
    """The positive arcs and the disjoint zero paths between them."""
    cycle = part[-1].v == part[0].u
    if cycle:
        first = next(i for i, e in enumerate(part) if e.cost)
        part = part[first:]+part[:first]
    paths = [] if cycle else [[part[0].u]]
    marked = []
    for e in part:
        if e.cost:
            marked.append(e.index)
            paths.append([])
        paths[-1].append(e.v)
    return tuple(marked), tuple(map(tuple, paths))


def _complete(n, edges, start, end, marked):
    left = {i: i for i in range(n)}
    right = left.copy()
    left[start], right[end] = n, n
    fixed = {}
    cols = set()
    for i in marked:
        a, b, w = edges[i]
        if a in fixed or b in cols or a not in left or b not in right or w == 0:
            return None
        fixed[a] = b, i
        cols.add(b)
    available = {(left[a], right[b]): i for a, (b, i) in fixed.items()}
    for i, (a, b, w) in enumerate(edges):
        if not w and a in left and b in right and a not in fixed and b not in cols:
            available.setdefault((left[a], right[b]), i)
    m = _matching(n+1, available)
    if m is None:
        return None
    return tuple(available[i, j] for i, j in enumerate(m))


def _try_profiles(n, s, t, edges, steps, walks):
    by_value = defaultdict(list)
    profiles = set()
    for walk in walks:
        parts = split(walk)
        keys = [(i == 0, sum(e.cost for e in part)) for i, part in enumerate(parts)]
        for key, part in zip(keys, parts):
            by_value[key].append(part)
        profiles.add((keys[0], *sorted(keys[1:])))
    arcs = [(e.u, e.v) for e in steps if e.cost == 0]
    # Choose a profile for which even the rarest type has many options.
    def support(profile):
        return min(len(by_value[key]) for key in profile)

    for profile in sorted(profiles, key=lambda p: (-support(p), p)):
        packets = [[pieces(part) for part in by_value[key]] for key in profile]
        groups = [[p for _, p in row] for row in packets]
        indices = select(n+s+t, arcs, groups)
        if indices is None:
            continue
        path = by_value[profile[0]][indices[0]]
        marked = [a for row, i in zip(packets, indices) for a in row[i][0]]
        ans = _complete(n, edges, path[0].u, path[-1].v-s, marked)
        if ans is None:
            raise AssertionError("a certified packet choice did not complete")
        return ans
    return None


def screen(n, s, t, edges, d):
    """Answer with a witness or a small separator for the walk condition."""
    edges = list(edges)
    bound = threshold(d)
    base, steps = contract(n, s, t, edges)
    walks, cut = layered_flow(n, s, t, steps, d)
    answer = None
    for w in walks:
        # In particular, a simple path suffices without any density promise.
        answer = _complete(n, edges, w[0].u, w[-1].v-s, [e.index for e in w if e.cost])
        if answer is not None:
            break
    if answer is None:
        answer = _try_profiles(n, s, t, edges, steps, walks)
    if answer is None and d == 1 and len(walks) >= bound:
        # The rank argument proves the sharper threshold two. With one
        # positive arc an exhaustive witness search is already polynomial.
        for edge, (_, _, cost) in enumerate(edges):
            if cost != 1:
                continue
            for start in range(n, n+s):
                for end in range(n, n+t):
                    answer = _complete(n, edges, start, end, (edge,))
                    if answer is not None:
                        break
                if answer is not None:
                    break
            if answer is not None:
                break
    if answer is None and len(walks) >= bound:
        # Local import avoids a circular import of the shared graph routines.
        from ascent import screen as pivot_screen
        answer = pivot_screen(n, s, t, edges, d).witness
        if answer is None:
            raise AssertionError("the theoretical flow bound was exceeded")
    if answer is None:
        return Answer("cut", base, len(walks), cut, None)
    rows = [edges[i][0] for i in answer]
    cols = [edges[i][1] for i in answer]
    if (len(rows) != n+1 or len(set(rows)) != n+1 or len(set(cols)) != n+1
            or not set(range(n)) <= set(rows) or not set(range(n)) <= set(cols)
            or sum(edges[i][2] for i in answer) != d):
        raise AssertionError("inconsistent matching witness")
    return Answer("yes", base, len(walks), cut, answer)
