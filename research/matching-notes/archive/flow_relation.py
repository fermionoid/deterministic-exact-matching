"""Small polynomial circulations isolating an edge or a vertex of the PM polytope.
Edges are ordered pairs (tail, head), with parallel copies indexed separately.
All procedures use integer data. PM feasibility uses Edmonds via networkx.
"""
from collections import defaultdict, deque
import networkx as nx


def vertices(edges, matching):
    return {v for e in matching for v in edges[e]}


def pm(n, edges, omit=(), force=None):
    deleted = set(omit)
    out = set()
    if force is not None:
        out.add(force)
        deleted.update(edges[force])
    graph = nx.Graph()
    graph.add_nodes_from(v for v in range(n) if v not in deleted)
    for e, (a, b) in enumerate(edges):
        if a not in deleted and b not in deleted:
            graph.add_edge(a, b, label=e)
    pairs = nx.max_weight_matching(graph, maxcardinality=True)
    if 2 * len(pairs) != len(graph):
        raise ValueError("No perfect matching satisfying the requested condition")
    return out | {graph[a][b]["label"] for a, b in pairs}


def path(edges, allowed, a, b):
    if a == b:
        return []
    adj = defaultdict(list)
    for e in sorted(allowed):
        u, v = edges[e]
        adj[u].append((v, e))
        adj[v].append((u, e))
    q = deque([a])
    pred = {a: None}
    while q and b not in pred:
        v = q.popleft()
        for u, e in adj[v]:
            if u not in pred:
                pred[u] = (v, e)
                q.append(u)
    if b not in pred:
        raise ValueError("Expected path missing")
    trail = []
    while b != a:
        b, e = pred[b]
        trail.append(e)
    return trail[::-1]


def isolate(n, edges, matching, *, boundary=None, other=None):
    """Return (polynomial coefficients by edge, lowest exponent) for 1 PM or 2.
    Exactly one of boundary=(u,v) and other=adjacent PM must be supplied.
    n counts vertices and must be positive and even. Graph is matching covered.
    """
    if (boundary is None) == (other is None):
        raise ValueError("Use either the fixed boundary or an adjacent matching")
    matching = set(matching)
    if n < 2 or 2 * len(matching) != n or len(vertices(edges, matching)) != n:
        raise ValueError("Expected a perfect matching")
    coeff = [dict() for _ in edges]
    active = set()

    def route(a, trail, i):
        for e in trail:
            u, v = edges[e]
            if a not in (u, v) or i in coeff[e]:
                raise ValueError("Invalid trail")
            coeff[e][i] = 1 if a == u else -1
            a = u + v - a
            active.add(e)
        return a

    if other is not None:
        other = set(other)
        diff = matching ^ other
        f = min(diff)
        u, v = edges[f]
        cycle = [f] + path(edges, diff - {f}, v, u)
        if set(cycle) != diff or len(other) * 2 != n or len(vertices(edges, other)) != n:
            raise ValueError("Second matching must be adjacent")
        end = route(u, cycle, 0)
        assert end == u
    else:
        u, v = boundary
        if u == v or not {u, v} <= set(range(n)):
            raise ValueError("Invalid boundary")
        trail = path(edges, matching ^ pm(n, edges, [u, v]), u, v)
        end = route(u, trail, 0)
        assert end == v

    covered = vertices(edges, active)
    deg = 0
    i = 0
    while len(covered) < n:
        i += 1
        f = next(e for e, (x, y) in enumerate(edges) if (x in covered) != (y in covered))
        u, v = edges[f]
        if u not in covered:
            u, v = v, u
        diff = matching ^ pm(n, edges, force=f)
        leg = [f]
        for e in path(edges, diff - {f}, v, u):
            leg.append(e)
            v = sum(edges[e]) - v
            if v in covered:
                break
        assert u != v and v in covered and len(leg) % 2 == 1
        loop = leg + path(edges, active, v, u)
        end = route(u, loop, i)
        assert end == u
        covered.update(vertices(edges, leg))
        deg += i * ((len(leg) - 1) // 2)
    return coeff, deg
