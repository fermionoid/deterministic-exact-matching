"""Pair tests and conditional expectations for spread.md and layered.md.

A packet is a sequence of disjoint directed paths, each a nonempty tuple of
vertices. Each group offers a nonempty list of packets with uniform weights.
Repeated entries count. Overlaps between different packets are allowed.
Vertices are numbered 0,...,n-1. All arithmetic for choices is exact.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations

import networkx as nx


def _flow_network(n, arcs, starts, ends, omit=None):
    s, t = 2*n, 2*n+1
    g = nx.DiGraph()
    g.add_nodes_from([s, t])
    for v in range(n):
        if v != omit:
            g.add_edge(2*v, 2*v+1, capacity=1)
    for u, v in sorted(arcs):
        if u != omit and v != omit and u != v:
            g.add_edge(2*u+1, 2*v, capacity=n+1)
    for v in starts:
        if v != omit:
            g.add_edge(s, 2*v, capacity=n+1)
    for v in ends:
        if v != omit:
            g.add_edge(2*v+1, t, capacity=n+1)
    return g, s, t


def linkage(n, arcs, starts, ends):
    """A maximum linkage, with free pairing. Returns paths in vertex order."""
    g, s, t = _flow_network(n, arcs, starts, ends)
    value, flow = nx.maximum_flow(g, s, t)
    paths = []
    for first, take in sorted(flow[s].items()):
        if not take:
            continue
        v = first
        path = []
        while v != t:
            path.append(v//2)
            v, = [w for w, amt in flow[v+1].items() if amt]
        paths.append(tuple(path))
    if len(paths) != value:
        raise AssertionError("flow extraction")
    return tuple(paths)


def bad_pair(n, arcs, p, q, k):
    """Could a cut of size < k have a first hit on p and a last hit on q?

    This is a sufficient conflict test. It allows deleting any vertices of
    the strict prefix and suffix, strengthening the test used by Menger.
    """
    if k < 2:
        return False
    pos = {v: i for i, v in enumerate(q)}
    for i, z in enumerate(p):
        if z not in pos:
            continue
        j = pos[z]
        if min(i, len(q)-j-1) < k-1:
            return True
        g, s, t = _flow_network(n, arcs, p[:i], q[j+1:], z)
        if nx.maximum_flow_value(g, s, t) < k-1:
            return True
    return False


def index_groups(n, arcs, groups):
    """Normalize iterables and check the packet hypothesis."""
    if not isinstance(n, int) or n < 0:
        raise ValueError("nonnegative order required")
    arcs = frozenset(tuple(e) for e in arcs)
    if any(not (0 <= i < n and 0 <= j < n) for i, j in arcs):
        raise ValueError("arc outside graph")
    groups = tuple(tuple(tuple(tuple(path) for path in packet) for packet in group)
                   for group in groups)
    for group in groups:
        if not group:
            raise ValueError("empty group")
        for packet in group:
            used = set()
            for p in packet:
                if (not p or set(p) & used or len(set(p)) != len(p)
                        or any(not (0 <= v < n) for v in p)
                        or any(e not in arcs for e in zip(p, p[1:]))):
                    raise ValueError("invalid path or intersection within a packet")
                used.update(p)
    return arcs, groups


def select(n, arcs, groups):
    """Return one index per group with zero pair conflicts, or None.

    None is inconclusive. It cannot occur under the load bound of Lemma 2.
    Lists may have different sizes. Duplicates are combined with multiplicity
    before calculating conditional expectations.
    """
    arcs, groups = index_groups(n, arcs, groups)
    k = sum(max(map(len, g)) for g in groups)
    hist = [Counter(g) for g in groups]

    @lru_cache(None)
    def conflict(first, second):
        return any(bad_pair(n, arcs, p, q, k) or bad_pair(n, arcs, q, p, k)
                   for p in first for q in second)

    chosen = []
    indices = []
    for i, group in enumerate(hist):
        best = None
        for packet in group:
            if any(conflict(packet, old) for old in chosen):
                continue
            value = sum(Fraction(sum(cnt for other, cnt in hist[j].items()
                                     if conflict(packet, other)), len(groups[j]))
                        for j in range(i+1, len(groups)))
            if best is None or value < best[0]:
                best = value, packet
                if value == 0:
                    break
        if best is None:
            return None
        chosen.append(best[1])
        indices.append(groups[i].index(best[1]))
    return tuple(indices)


def join(n, arcs, groups):
    """Return (packet indices, disjoint paths), or None outside the promise."""
    arcs, groups = index_groups(n, arcs, groups)
    selected = select(n, arcs, groups)
    if selected is None:
        return None
    paths = [p for g, a in zip(groups, selected) for p in g[a]]
    result = linkage(n, arcs, [p[0] for p in paths], [p[-1] for p in paths])
    if len(result) != len(paths):
        raise AssertionError("pair test missed a cut")
    return selected, result


def average_conflicts(n, arcs, groups):
    """Exact expected number of conflicting packet pairs, for audits."""
    arcs, groups = index_groups(n, arcs, groups)
    k = sum(max(map(len, g)) for g in groups)
    expected = Fraction()
    for row, col in combinations(groups, 2):
        count = sum(any(bad_pair(n, arcs, p, q, k) or bad_pair(n, arcs, q, p, k)
                        for p in left for q in right)
                    for left in row for right in col)
        expected += Fraction(count, len(row)*len(col))
    return expected
