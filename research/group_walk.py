"""A single optional path with disjoint cycles in a finite abelian group.

Research draft. See walks.md. The vertex order is n internal vertices,
s optional sources, t optional sinks. Arc labels are tuples for Group.
The answer includes a packing when one exists, and otherwise a set of
vertices meeting every target walk. A separator alone is not a NO proof.
"""
from dataclasses import dataclass
import networkx as nx

from fixed_group import Group


@dataclass(frozen=True)
class Answer:
    path: tuple[int, ...] | None
    cycles: tuple[tuple[int, ...], ...]
    separator: frozenset[int]


def _input(n, s, t, edges, G):
    if any(not isinstance(x, int) or x < 0 for x in (n, s, t)):
        raise ValueError("nonnegative integer sizes required")
    E = []
    for u, v, raw in edges:
        if (not isinstance(u, int) or not isinstance(v, int) or
                not 0 <= u < n+s or not (0 <= v < n or n+s <= v < n+s+t)):
            raise ValueError("sources have no inputs, sinks have no outputs")
        E.append((u, v, G.norm(raw)))
    return E


def _separate(n, s, t, E, G, goals):
    """Project a minimum cut of the group lift. Each state has unit capacity."""
    src, dst = -1, -2
    g = nx.DiGraph()
    g.add_nodes_from([src, dst])
    units = [(v, a) for v in range(n+s+t) for a in sorted(G.full)]
    big = 1+len(units)
    for v, a in units:
        g.add_edge((v, a, 0), (v, a, 1), capacity=1)
        if n <= v < n+s and a == G.zero:
            g.add_edge(src, (v, a, 0), capacity=big)
        if v >= n+s and a in goals:
            g.add_edge((v, a, 1), dst, capacity=big)
    for u, v, w in E:
        for a in sorted(G.full):
            g.add_edge((u, a, 1), (v, G.add(a, w), 0), capacity=big)
    size, (left, right) = nx.minimum_cut(g, src, dst)
    cut = [(v, a) for v, a in units if (v, a, 0) in left and (v, a, 1) in right]
    if len(cut) != size:
        raise AssertionError("expected a cut made of states")
    return frozenset(v for v, _ in cut)


def _unpack(n, E, ids, G, want):
    out = {E[i][0]: i for i in ids}
    if len(out) != len(ids) or len({E[i][1] for i in ids}) != len(ids):
        raise AssertionError("degree check")
    source, = [x for x in out if x >= n]
    path = []
    v = source
    while v in out:
        i = out.pop(v)
        path.append(i)
        v = E[i][1]
    if v < n:
        raise AssertionError("path without a sink")
    cycles = []
    while out:
        v = start = min(out)
        c = []
        while v in out:
            i = out.pop(v)
            c.append(i)
            v = E[i][1]
        if v != start:
            raise AssertionError("broken cycle")
        cycles.append(tuple(c))
    if G.total(E[i][2] for i in ids) != want:
        raise AssertionError("incorrect group sum")
    return Answer(tuple(path), tuple(cycles), frozenset())


def solve(n, s, t, edges, orders, target):
    """Use the fixed-group matching algorithm and a separate lift cut.

    The running-time guarantee is for fixed orders. Returns input arc
    positions. Endpoints may be in the separator.
    """
    G = Group(orders)
    E = _input(n, s, t, edges, G)
    target = G.norm(target)
    # Identify all optional rows, and separately all optional columns.
    # Identities have a private sentinel and are discarded in the answer.
    choices = {(u, u, G.zero): None for u in range(n)}
    for i, (u, v, w) in enumerate(E):
        choices.setdefault((min(n, u), min(n, v), w), i)
    matching = G.find_matching(n+1, list(choices), target)
    if matching is not None:
        ids = [choices[e] for e in matching if choices[e] is not None]
        return _unpack(n, E, ids, G, target)
    return Answer(None, (), _separate(n, s, t, E, G, {target}))
