"""Test rational edge costs for integrality on a nonempty perfect matching face.

All projections retain the original IDs.  To optimize on any projection,
extend the local objective by zeros and call the original oracle just once.
"""
from fractions import Fraction
from math import lcm

from tight_span import _cut


def _potentials(n, ends, cost, mod):
    """Can real p satisfy p[u]+p[v] = cost[e] modulo mod?"""
    adj = [[] for _ in range(n)]
    for e, (u, v) in ends.items():
        adj[u].append((v, cost[e]))
        adj[v].append((u, cost[e]))
    # p[v] = sign[v]*p[root] + offset[v] on each spanning tree.
    sign, offset = [0]*n, [0]*n
    for root in range(n):
        if sign[root]:
            continue
        sign[root] = 1
        twice_root = None
        todo = [root]
        while todo:
            u = todo.pop()
            for v, w in adj[u]:
                if not sign[v]:
                    sign[v] = -sign[u]
                    offset[v] = (w-offset[u]) % mod
                    todo.append(v)
                    continue
                need = (w-offset[u]-offset[v]) % mod
                if sign[u] != sign[v]:
                    if need:
                        return False
                else:
                    value = (sign[u]*need) % mod
                    if twice_root is not None and twice_root != value:
                        return False
                    twice_root = value
        # The root may be half-integral even when mod is even.
    return True


def _ten_vertex_atom(ends, cost, mod, reference):
    """Check all simple matchings at order ten, including the Petersen case."""
    adj = [{} for _ in range(10)]
    for e, (u, v) in ends.items():
        if v in adj[u] and adj[u][v] != cost[e]:
            # Every remaining edge occurs, and parallel copies interchange.
            return False
        adj[u][v] = adj[v][u] = cost[e]

    def visit(vertices, total):
        if not vertices:
            return total % mod == reference
        u = min(vertices)
        return all(visit(vertices-{u, v}, total+w)
                   for v, w in adj[u].items() if v in vertices)

    return visit(set(range(10)), 0)


def _components(n, ends):
    adj = [[] for _ in range(n)]
    for u, v in ends.values():
        adj[u].append(v)
        adj[v].append(u)
    seen = set()
    for root in range(n):
        if root in seen:
            continue
        part = {root}
        todo = [root]
        while todo:
            for v in adj[todo.pop()]:
                if v not in part:
                    part.add(v)
                    todo.append(v)
        seen.update(part)
        yield part


def _project(part, ends, cost, samples, cross, mod):
    """Keep a component, or keep one shore and contract its complement."""
    index = {v: i for i, v in enumerate(sorted(part))}
    proxy = len(part)
    local = {e: (index.get(u, proxy), index.get(v, proxy))
             for e, (u, v) in ends.items() if u in part or v in part}
    weights = {e: cost[e] for e in local}
    projected = []
    pending = set(cross)
    for M in samples:
        projected.append(tuple(e for e in M if e in local))
        if pending:
            # Use the first witness of e on BOTH shores as its reference.
            for e in M:
                if e in pending:
                    outside = sum(cost[j] for j in M if j not in local)
                    weights[e] = (cost[e]+outside) % mod
                    pending.remove(e)
                    break
    assert not pending
    return proxy+int(bool(cross)), local, weights, list(dict.fromkeys(projected))


def integral(n, edges, opt, weights):
    """Whether every perfect matching in the given face has integral weight.

    Vertices are 0..n-1.  The loopless triples in edges may be parallel.
    Their third field is ignored.  opt(costs) minimizes integer edge costs
    on the specified nonempty face and returns original edge IDs.  weights
    contains one rational per edge.

    The root needs a single integral reference value plus constancy modulo
    one.  Each connected component can be checked for constancy separately.
    Across a tight cut, both local costs include the fee of a fixed opposing
    completion for their crossing edge.  For any parent matching using e,
    its cost is the sum of these two local costs minus the cost of the
    reference matching for e.  Thus constancy on both projections suffices.
    Conversely each local cost is attained in the parent by gluing on e,
    since an optimal face permits exchanging the two interiors on e.
    """
    m = len(edges)
    if n < 0 or n % 2 or len(weights) != m:
        raise ValueError("expected even vertex count and one weight per edge")
    ends = {}
    for e, (u, v, _) in enumerate(edges):
        if u == v or not (0 <= u < n and 0 <= v < n):
            raise ValueError("expected loopless edges on 0..n-1")
        ends[e] = (u, v)
    w = tuple(map(Fraction, weights))
    mod = lcm(*(x.denominator for x in w))
    if mod == 1:
        return True
    cost = {e: (x.numerator*(mod//x.denominator)) % mod
            for e, x in enumerate(w)}

    def maximize(ids):
        obj = [0]*m
        for e in ids:
            obj[e] = -1
        return tuple(sorted(opt(tuple(obj))))

    # The union of the samples equals the support of the face.
    unseen = set(ends)
    samples = []
    while unseen:
        M = maximize(unseen)
        if sum(cost[e] for e in M) % mod:
            return False
        if unseen.isdisjoint(M):
            break
        samples.append(M)
        unseen.difference_update(M)
    if not samples:
        raise ValueError("opt must return a perfect matching in a nonempty face")
    for e in unseen:
        del ends[e]

    stack = [_project(part, ends, cost, samples, (), mod)
             for part in _components(n, ends)]
    while stack:
        size, E, fees, witnesses = stack.pop()
        reference = sum(fees[e] for e in witnesses[0]) % mod
        if any(sum(fees[e] for e in M) % mod != reference for M in witnesses):
            return False
        if _potentials(size, E, fees, mod):
            continue
        while True:
            part = _cut(size, E, witnesses[0], witnesses)
            if part is None:
                # All support edges occur and no nontrivial odd cut is
                # tight, so this face is the entire matching polytope of
                # its support.  The Lovasz matching lattice theorem gives
                # saturation for this brick/brace unless it is Petersen.
                # In a saturated atom, constancy modulo one forces the
                # vertex potentials tested above (integer degree kernel).
                if size != 10 or not _ten_vertex_atom(E, fees, mod, reference):
                    return False
                break
            cross = {e for e, (u, v) in E.items() if (u in part) != (v in part)}
            M = tuple(e for e in maximize(cross) if e in E)
            if sum(fees[e] for e in M) % mod != reference:
                return False
            if len(cross.intersection(M)) == 1:
                # Each child is itself a face.  On its cut edges assign
                # the original exposing objective's optimal opposite
                # completion costs to see this, without computing them.
                for side in (part, set(range(size))-part):
                    stack.append(_project(side, E, fees, witnesses, cross, mod))
                break
            # All old witnesses cross once, so M increases affine rank.
            # At most m such trials per node and O(n) nodes.
            witnesses.append(M)
    return True
