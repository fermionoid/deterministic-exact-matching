"""All totals of bipartite perfect matchings, parameterized by their number.

An unknown Freiman re-encoding is recovered on an integral set of samples.
See span.md. Deterministic exact arithmetic. Heavy dependence on the number
of distinct totals. We never enumerate all integers between large weights.
"""
from collections import Counter, defaultdict
from itertools import product

from integer_sections import dot, rref
from span_matching import SpanMatcher


def _routes(root, adj):
    paths = {root: ()}
    todo = [root]
    for u in todo:
        for v, edge in adj[u]:
            if v not in paths:
                paths[v] = paths[u]+(edge,)
                todo.append(v)
    return paths


def _cycles(root, walk, arcs):
    """Split off cycles at repeated vertices. Each one is a possible exchange."""
    stack, pos = [root], {root: 0}
    taken = []
    for edge in walk:
        i, v, _ = arcs[edge]
        if stack[-1] != i:
            raise ArithmeticError("broken route")
        taken.append(edge)
        if v not in pos:
            pos[v] = len(stack)
            stack.append(v)
        else:
            j = pos[v]
            yield sum(arcs[t][2] for t in taken[j:])
            for u in stack[j+1:]:
                del pos[u]
            del stack[j+1:]
            del taken[j:]
    if taken:
        raise ArithmeticError("expected a closed walk")


def samples(n, edges, reference):
    """Return distinct nonzero cycle gains and their integer coefficient rows.

    Summing the rows over any matching and taking the dot product with the
    gain vector recovers its original weight minus the reference weight.
    """
    inverse, base = {}, {}
    for eid in reference:
        i, j, w = edges[eid]
        inverse[j], base[i] = i, w
    arcs, out, back = [], defaultdict(list), defaultdict(list)
    for t, (i, j, w) in enumerate(edges):
        v = inverse[j]
        arcs.append((i, v, w-base[i]))
        out[i].append((v, t))
        back[v].append((i, t))
    rows = [Counter() for e in edges]
    todo = set(range(n))
    while todo:
        root = min(todo)
        P, R = _routes(root, out), _routes(root, back)
        scc = P.keys() & R.keys()
        todo.difference_update(scc)
        for i in sorted(scc):
            for v, edge in out[i]:
                if v not in scc:
                    continue
                suffix = R[v][::-1]
                rows[edge].update(_cycles(root, P[i]+(edge,)+suffix, arcs))
                rows[edge].subtract(_cycles(root, P[v]+suffix, arcs))
    totals = tuple(sorted({g for row in rows for g in row if g != 0}))
    return totals, tuple(tuple(row[g] for g in totals) for row in rows)


def _encode(edges, rows, values):
    return tuple((i, j, dot(cols, values)) for (i, j, _), cols in zip(edges, rows))


def compressed(n, edges):
    """Find a bounded-width scalar encoding sufficient to recover every weight."""
    model = SpanMatcher(n, edges)
    if model.low is None or model.width == 0:
        return model
    edges = model.edges
    totals, rows = samples(n, edges, model.low.ids)
    t = len(totals)
    if not t:
        raise ArithmeticError("missing nonzero cycle sample")
    bound, good = 1, []

    def rank(vs):
        return len(rref(vs, t)[1])

    while True:
        for candidate in product(range(-bound, bound+1), repeat=t):
            if not any(candidate) or next(x for x in candidate if x) < 0:
                continue
            if rank(good+[candidate]) == len(good):
                continue
            trial = SpanMatcher(n, _encode(edges, rows, candidate))
            # The width test may start passing at a later bound, even for a
            # small vector. Test every norm shell again at that later bound.
            if trial.width > 2*bound:
                continue
            good.append(candidate)
            if rank(good+[totals]) == len(good):
                code = tuple(sum(g[i]*(2*bound+1)**j for j, g in enumerate(good))
                             for i in range(t))
                return SpanMatcher(n, _encode(edges, rows, code))
        bound += 1


def spectrum(n, edges):
    """No promise and no advance list of the possible weights are needed."""
    edges = tuple(tuple(e) for e in edges)
    model = compressed(n, edges)
    result = {}
    for matching in model.spectrum().values():
        value = sum(edges[i][2] for i in matching)
        result[value] = matching
    return result
