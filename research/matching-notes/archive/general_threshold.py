"""Certified integer affine generators for all perfect matching price caps.

Use generators(n, edges, base). Vertices are 0..n-1 on the whole graph.
An edge is (u, v, integer_price); base lists the input edge indices of a
minimum-price perfect matching. Parallel edges retain their own indices.
None means no certificate was obtained, and is never a decision of infeasibility.
"""
from collections import Counter
from dataclasses import dataclass
from itertools import chain

from threshold_lattice import _paths


@dataclass(frozen=True)
class Obstruction:
    """Arcs are (tail, head, input edge ID). Odd components list input edge IDs."""
    reason: str
    cycle: tuple = ()
    odd_component: tuple = ()
    conflict: tuple = ()
    removed: tuple = ()


def _negative_cycle(n, arcs):
    """Bellman-Ford with a zero-cost source to all vertices."""
    dist, pred = [0]*n, [None]*n
    for _ in range(n):
        changed = None
        for u, v, c, arc in arcs:
            if dist[v] > dist[u] + c:
                dist[v], pred[v], changed = dist[u]+c, arc, v
        if changed is None:
            return ()
    v = changed
    for _ in range(n):
        v = pred[v][0]
    start, cycle = v, []
    while True:
        cycle.append(pred[v])
        v = pred[v][0]
        if v == start:
            return tuple(reversed(cycle))


def _cycles(root, walk):
    """Split a closed walk while preserving oriented arc occurrences."""
    trace, stack, pos = [root], [], {root: 0}
    for arc in walk:
        u, v, _ = arc
        assert trace[-1] == u
        stack.append(arc)
        if v not in pos:
            pos[v] = len(trace)
            trace.append(v)
            continue
        k = pos[v]
        yield stack[k:]
        for x in trace[k+1:]:
            del pos[x]
        del trace[k+1:]
        del stack[k:]
    assert not stack and trace == [root]


def _split(edges, base, owner, cycle):
    """Alternately color 2*base + projection(cycle), or fail on an odd component."""
    multiplicity = Counter(base + base)
    for _, head, e in cycle:
        multiplicity[e] += 1
        multiplicity[owner[head]] -= 1
    # Token indices distinguish the two copies of a doubled edge.
    tokens = list(multiplicity.elements())
    incidence = [[] for _ in owner]
    for token, e in enumerate(tokens):
        u, v, _ = edges[e]
        incidence[u].append(token)
        incidence[v].append(token)
    assert all(len(pair) == 2 for pair in incidence)
    seen = set()
    parts = ([], [])
    for root in range(len(owner)):
        if root in seen:
            continue
        u, previous, color, component = root, None, 0, []
        while u not in seen:
            seen.add(u)
            i, j = incidence[u]
            previous = j if i == previous else i
            e = tokens[previous]
            parts[color].append(e)
            component.append(e)
            color ^= 1
            a, b, _ = edges[e]
            u = b if a == u else a
        assert u == root
        if color:
            return None, tuple(component)
    return tuple(tuple(sorted(part)) for part in parts), ()


def generators(n, edges, base, max_depth=0):
    """Return sorted (price, sorted edge IDs) samples, or None if uncertified.

    In a successful result all samples with price <= t generate the integer
    affine lattice of all perfect matchings with price <= t, for every t.
    Invalid or nonoptimal matching inputs also return None. A blocked node
    may branch on a conflicting mate pair up to max_depth times on a path.
    This costs at most 2**(max_depth+1)-1 calls to the certificate check.
    """
    return diagnose(n, edges, base, max_depth)[0]


def diagnose(n, edges, base, max_depth=0):
    """Return (samples, None) on success or (None, Obstruction) on failure."""
    edges = list(edges)
    if not isinstance(max_depth, int) or max_depth < 0:
        raise ValueError("max_depth must be a nonnegative integer")
    if not isinstance(n, int) or n < 0 or any(
            not all(isinstance(z, int) for z in (u, v, c))
            or not (0 <= u < n and 0 <= v < n and u != v) for u, v, c in edges):
        raise ValueError("expected a loopless graph with integer prices")
    if base is None:
        return None, Obstruction("invalid base")
    base = tuple(base)
    if len(base)*2 != n or any(not isinstance(e, int) or not 0 <= e < len(edges)
                               for e in base):
        return None, Obstruction("invalid base")
    base = tuple(sorted(base))
    if not n:
        return [(0, ())], None
    mate, owner = [-1]*n, [-1]*n
    for e in base:
        u, v, _ = edges[e]
        if owner[u] != -1 or owner[v] != -1:
            return None, Obstruction("invalid base")
        mate[u], mate[v] = v, u
        owner[u] = owner[v] = e

    # The two orientations use different heads, even for a parallel edge.
    arcs = []
    for e, (a, b, c) in enumerate(edges):
        if e == owner[a]:
            continue
        for u, v in ((a, b), (b, a)):
            head = mate[v]
            arcs.append((u, head, c-edges[owner[head]][2], (u, head, e)))
    samples = {base}
    pending = [frozenset()]
    while pending:
        removed = pending.pop()
        active = [a for a in arcs if a[0] not in removed and a[1] not in removed]
        bad = _collect(edges, base, owner, active, removed, samples)
        if bad is None:
            continue
        cycle, odd = bad
        vertices = {u for u, _, _ in cycle}
        conflict = next(((u, mate[u]) for u in sorted(vertices)
                         if mate[u] in vertices), ())
        if not conflict or len(removed) >= max_depth:
            reason = "odd component" if odd else "negative cycle"
            return None, Obstruction(reason, tuple(cycle), odd, conflict,
                                     tuple(sorted(removed)))
        # Every genuine alternating cycle omits one endpoint of this pair.
        # Keep the original base and all original edges for the projection.
        pending.extend(removed | {v} for v in conflict)
    return sorted((sum(edges[e][2] for e in M), M) for M in samples), None


def _collect(edges, base, owner, arcs, removed, samples):
    n = len(owner)
    negative = _negative_cycle(n, arcs)
    if negative:
        return negative, ()
    for root in range(n):
        if root in removed:
            continue
        out = _paths(n, arcs, root)
        back = _paths(n, arcs, root, True)
        walks = (out[u] + back[u] for u in out if u in back)
        via_arc = (out[u] + (arc,) + back[v] for u, v, _, arc in arcs
                   if u in out and v in back)
        for walk in chain(walks, via_arc):
            for cycle in _cycles(root, walk):
                pair, odd = _split(edges, base, owner, cycle)
                if pair is None:
                    return cycle, odd
                samples.update(pair)
    return None
