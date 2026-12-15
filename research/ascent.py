"""A second layered test, using only base changes and ordinary matching.

Research draft, awaiting independent review. See ascent.md. Same inputs
as layered.screen. The returned separator contains *unlayered* vertices
in the coordinates of the displayed initial base. It hits every walk of
the target cost. A cut, even an empty one, is inconclusive.
"""
from collections import Counter
from dataclasses import dataclass

from layered import Step, contract, layered_flow, split


@dataclass(frozen=True)
class Result:
    status: str
    base: tuple[int, ...]
    witness: tuple[int, ...] | None
    separator: frozenset[int]
    rounds: tuple[tuple[int, int, int], ...]


def budget(d):
    """Sum_{t=0}^{d-1} (d-t)(t+1)^2."""
    if not isinstance(d, int) or d < 0:
        raise ValueError("nonnegative integer target required")
    return d*(d+1)**2*(d+2)//12


def _walk(n, s, t, steps, goals, avoid=()):
    """One walk reaching any listed cost, in the graph minus avoid."""
    if not goals:
        return None
    arcs = [[] for _ in range(n+s+t)]
    for e in steps:
        if e.u not in avoid and e.v not in avoid:
            arcs[e.u].append(e)
    queue = [(v, 0) for v in range(n, n+s) if v not in avoid]
    prev = dict.fromkeys(queue)
    horizon = max(goals)
    for v, h in queue:
        if v >= n+s and h in goals:
            path = []
            while prev[v, h] is not None:
                e = prev[v, h]
                path.append(e)
                v, h = e.u, h-e.cost
            return tuple(reversed(path))
        for e in arcs[v]:
            target = (e.v, h+e.cost)
            if target not in prev and target[1] <= horizon:
                prev[target] = e
                queue.append(target)
    return None


def _change(n, s, edges, current, matching):
    """Fix positive edges of matching and contract its zero edges.

    Gaps in the row numbering are left isolated. The index of an edge
    always refers to the original input, including parallel copies.
    """
    rows = {edges[e][0] for e in matching if edges[e][2] == 0}
    inv = {edges[e][1]: edges[e][0] for e in matching if edges[e][2] == 0}
    out = []
    for arc in current:
        u, v, w = edges[arc.index]
        if (u >= n or u in rows) and (v >= n or v in inv):
            out.append(Step(u, inv.get(v, v+s), w, arc.index))
    return out, len(matching)-len(rows)


def _install(n, edges, base, part, cost, *, optional):
    update = {edges[i][0]: i for i in base}
    update.update((e.u, e.index) for e in part)
    ids = tuple(update.values())
    left = Counter(edges[i][0] for i in base)
    right = Counter(edges[i][1] for i in base)
    if optional:
        left[edges[part[0].index][0]] += 1
        right[edges[part[-1].index][1]] += 1
        assert edges[part[0].index][0] >= n and edges[part[-1].index][1] >= n
    if (left != Counter(edges[i][0] for i in ids)
            or right != Counter(edges[i][1] for i in ids)
            or sum(edges[i][2] for i in ids) != cost):
        raise AssertionError("bad installation")
    return ids


def screen(n, s, t, edges, d):
    """Return an extension, or an O(d^4)-vertex separator for exact-cost walks."""
    cap = budget(d)
    E = list(edges)
    M, original = contract(n, s, t, E)
    gone = set()
    trace = []
    while True:
        current = [e for e in original if e.u not in gone and e.v not in gone]
        base = tuple(e for i, e in enumerate(M) if i not in gone)
        if _walk(n, s, t, current, {d}) is None:
            if len(gone) > cap:
                raise AssertionError("separator bound exceeded")
            return Result("cut", M, None, frozenset(gone), tuple(trace))
        known = {0: base}
        while True:
            h = next(h for h in sorted(known, reverse=True)
                     if _walk(n, s, t, current, {d-h}) is not None)
            r = d-h
            alt, p = _change(n, s, E, current, known[h])
            lower = {d-f for f in known if f > h}
            cut = ()
            if lower:
                _, cut = layered_flow(n, s, t, alt, r-1, levels=lower)
            if len(cut) > p*r:
                raise AssertionError("unexpected lower-layer flow")
            blocked = {v for v, _ in cut}
            walk = _walk(n, s, t, alt, {r}, blocked)
            if walk is None:
                _, separator = layered_flow(n, s, t, current, r)
                if not 0 < len(separator) <= p*(r+1)**2:
                    raise AssertionError("unexpected original layer cut")
                if r in {entry[0] for entry in trace}:
                    raise AssertionError("a permanently removed cost reappeared")
                gone.update(v for v, _ in separator)
                trace.append((r, p, len(separator)))
                break
            path, *cycles = split(walk)
            if not cycles:
                ids = _install(n, E, known[h], path, d, optional=True)
                ids += tuple(e for i, e in enumerate(M) if i in gone)
                if (len(ids) != n+1
                        or len({E[e][0] for e in ids}) != n+1
                        or len({E[e][1] for e in ids}) != n+1
                        or sum(E[e][2] for e in ids) != d):
                    raise AssertionError("invalid final matching")
                return Result("yes", M, ids, frozenset(), tuple(trace))
            cycle = cycles[0]
            value = h+sum(e.cost for e in cycle)
            if value in known or value > d:
                raise AssertionError("cycle did not yield a new cost")
            known[value] = _install(n, E, known[h], cycle, value, optional=False)
