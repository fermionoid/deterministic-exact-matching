"""Bipartite residue table for a supplied pin budget, with witnesses.

A full table is certified directly. None means the budget was exhausted,
without any inference about missing residues. See bip_prime.md for the
existence argument for a computable uniform budget when q is prime.
"""
from collections import deque
from itertools import combinations

import networkx as nx


def _matching(edges, ids, left, right):
    if len(left) != len(right):
        return None
    if not left:
        return ()
    out = {u: [] for u in left}
    for i in ids:
        u, v, _ = edges[i]
        if u in left and v in right:
            out[u].append(i)
    row, col = {}, {}
    for u0 in sorted(left):
        queue = deque([u0])
        prev = {}
        tip = None
        while queue and tip is None:
            u = queue.popleft()
            for i in out[u]:
                _, v, _ = edges[i]
                if v in prev:
                    continue
                prev[v] = i
                if v not in col:
                    tip = v
                    break
                queue.append(col[v])
        if tip is None:
            return None
        while True:
            e = prev[tip]
            x = edges[e][0]
            old = row.get(x)
            row[x] = e
            col[tip] = x
            if old is None:
                break
            tip = edges[old][1]
    return tuple(row[u] for u in sorted(left))


def _inspect(edges, positions, q):
    """Return (nonzero cycle of arc IDs or None, SCCs in topological order)."""
    graph = nx.DiGraph()
    graph.add_nodes_from(sorted(positions))
    outgoing = {v: [] for v in positions}
    for i, (u, v, w) in enumerate(edges):
        if u in positions and v in positions:
            graph.add_edge(u, v, idx=i)
            outgoing[u].append(i)
    dag = nx.condensation(graph)
    groups = [dag.nodes[c]["members"] for c in nx.topological_sort(dag)]
    for part in groups:
        root = min(part)
        paths = {root: ()}
        pot = {root: 0}
        stack = [root]
        while stack:
            u = stack.pop()
            for i in outgoing[u]:
                _, v, w = edges[i]
                if v not in part:
                    continue
                if v not in paths:
                    paths[v] = paths[u] + (i,)
                    pot[v] = (pot[u] + w) % q
                    stack.append(v)
                elif (pot[u] + w - pot[v]) % q:
                    back = nx.shortest_path(graph, v, root)
                    end = tuple(graph[x][y]["idx"] for x, y in zip(back, back[1:]))
                    walk = paths[v] + end
                    if sum(edges[e][2] for e in walk) % q == 0:
                        walk = paths[u] + (i,) + end
                    verts, arcs = [root], []
                    for e in walk:
                        y = edges[e][1]
                        arcs.append(e)
                        if y in verts:
                            j = verts.index(y)
                            if sum(edges[t][2] for t in arcs[j:]) % q:
                                return tuple(arcs[j:]), None
                            verts, arcs = verts[:j + 1], arcs[:j]
                        else:
                            verts.append(y)
                    raise AssertionError("nonzero closed walk decomposed into zero cycles")
    return None, groups


def _preselect(edges, pins):
    """Enumerate the restriction of a matching to arcs incident to pins."""
    pending = [(set(), set(), ())]
    while pending:
        left, right, used = pending.pop()
        if pins <= left and pins <= right:
            yield used
            continue
        side = 0 if pins - left else 1
        vertex = min(pins - (left if side == 0 else right))
        for i, (u, v, _) in enumerate(edges):
            if edges[i][side] == vertex and u not in left and v not in right:
                pending.append((left | {u}, right | {v}, used + (i,)))


def _table(edges, pins, groups, q):
    ways = {}
    comp = {u: i for i, group in enumerate(groups) for u in group}
    inner = [[] for _ in groups]
    cross = [[] for _ in groups]
    for i, (u, v, _) in enumerate(edges):
        if u in pins or v in pins:
            continue
        assert comp[u] <= comp[v]
        (inner if comp[u] == comp[v] else cross)[comp[u]].append(i)
    isolated = set(range(len(groups)))
    for j, ids in enumerate(cross):
        if ids:
            isolated.discard(j)
            for e in ids:
                isolated.discard(comp[edges[e][1]])
    for preset in _preselect(edges, pins):
        # A component with no cross-arcs must balance at the pins already.
        balance = {}
        for e in preset:
            u, v, _ = edges[e]
            if u not in pins and comp[u] in isolated:
                balance[comp[u]] = balance.get(comp[u], 0) + 1
            if v not in pins and comp[v] in isolated:
                balance[comp[v]] = balance.get(comp[v], 0) - 1
        if any(balance.values()):
            continue
        frontier = {((), sum(edges[e][2] for e in preset) % q): preset}
        for j, group in enumerate(groups):
            nxt = {}
            for (open_ids, cost), witness in frontier.items():
                past = tuple(e for e in open_ids if edges[e][1] not in group)
                left = {edges[e][0] for e in preset}
                right = {edges[e][1] for e in preset + open_ids}
                pool = [e for e in cross[j]
                        if edges[e][0] not in left and edges[e][1] not in right]
                # Local balance fixes the number of outgoing cross-arcs.
                count = len(group - left) - len(group - right)
                if not 0 <= count <= len(pins) - len(past):
                    continue
                for extra in combinations(pool, count):
                    src = {edges[e][0] for e in extra}
                    dst = {edges[e][1] for e in extra}
                    if len(src) != count or len(dst) != count:
                        continue
                    local = _matching(edges, inner[j], group - left - src, group - right)
                    if local is None:
                        continue
                    delta = sum(edges[e][2] for e in extra + local)
                    key = (past + extra, (cost + delta) % q)
                    nxt.setdefault(key, witness + extra + local)
            frontier = nxt
            if not frontier:
                break
        for (pending, cost), witness in frontier.items():
            assert not pending
            ways.setdefault(cost, witness)
        if len(ways) == q:
            break
    return ways


def residues(n, edges, q, budget):
    """Edges (left, right, weight) have endpoints numbered 0..n-1 per side.

    Return residue -> tuple of input edge indices, or None if inconclusive.
    Verified witnesses and pinned DP are valid for composite q as well.
    """
    if n < 0 or q < 1 or budget < 0:
        raise ValueError("invalid sizes")
    edges = list(edges)
    if any(not (0 <= u < n and 0 <= v < n) for u, v, _ in edges):
        raise ValueError("bad endpoint")
    if len(edges) < n:
        return {}
    positions = set(range(n))
    base = _matching(edges, range(len(edges)), positions, positions)
    if base is None:
        return {}
    perm = {edges[e][1]: edges[e][0] for e in base}
    offset = sum(edges[e][2] for e in base)
    arcs = [(u, perm[v], (w - edges[base[u]][2]) % q) for u, v, w in edges]

    # Early certificate from disjoint cycles. No structural bound is used here.
    packed = {0: base}
    live = positions.copy()
    while len(packed) < q:
        cycle, _ = _inspect(arcs, live, q)
        if not cycle:
            break
        touched = {arcs[e][0] for e in cycle}
        live -= touched
        delta = sum(arcs[e][2] for e in cycle)
        for cost, old in tuple(packed.items()):
            keep = tuple(e for e in old if arcs[e][0] not in touched)
            packed.setdefault((cost + delta) % q, keep + cycle)
    if len(packed) == q:
        return {(r + offset) % q: ids for r, ids in packed.items()}

    # Iterative deepening returns a minimum pin set even with a loose budget.
    for limit in range(min(budget, n) + 1):
        pending = [set()]
        while pending:
            pins = pending.pop()
            cycle, groups = _inspect(arcs, positions - pins, q)
            if cycle is None:
                result = _table(arcs, pins, groups, q)
                return {(r + offset) % q: ids for r, ids in result.items()}
            if len(pins) < limit:
                pending.extend(pins | {arcs[e][0]} for e in cycle)
    return None
