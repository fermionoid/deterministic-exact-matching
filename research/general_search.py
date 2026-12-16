"""Enumerate the descriptions in general-search.md.

Research draft · Awaiting independent review.
Input edges are individually indexed undirected (u, v, red) triples.
An optional smaller pin cap permits inconclusive answers.
"""

from collections import Counter
from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations
from math import isqrt

import networkx as nx

from short_cycles import all_totals as bipartite_totals


@dataclass(frozen=True)
class Limits:
    scale: int
    levels: int
    radius: int
    short: int
    long: int
    pins: int


def parameters(n):
    L = max(1, (2*n-1).bit_length())
    a = max(4*(L+1), 1 + isqrt(isqrt(max(0, n-1)//(L+1)**2)))
    R = 512*a*(L+1)**2
    p, q = R+1, R+512*a*a*(L+1)
    bound = (2*q-1)*p + (p-1)*q + ((289*L+1)*n)//a
    return Limits(a, L, R, p, q, min(n//2, bound))


def local_limit(n):
    """A smaller subset table is safe when all full witnesses are enumerated."""
    bounds = parameters(n)
    return min(18, bounds.scale) if bounds.pins == n//2 else bounds.scale


def union_totals(X, Y):
    out = {}
    for t, M in X.items():
        for s, N in Y.items():
            out.setdefault(t+s, M+N)
    return out


def perfect(V, E, ids, sign=1):
    """Ordinary minimum signed cost, with parallel edges reduced locally."""
    if len(V) % 2:
        return None
    G = nx.Graph()
    G.add_nodes_from(sorted(V))
    for i in ids:
        u, v, color = E[i]
        if u in V and v in V:
            score = -sign * color
            if not G.has_edge(u, v) or G[u][v]["weight"] < score:
                G.add_edge(u, v, weight=score, index=i)
    M = nx.max_weight_matching(G, maxcardinality=True)
    if 2*len(M) != len(V):
        return None
    return tuple(sorted(G[u][v]["index"] for u, v in M))


def value(E, M):
    return sum(E[i][2] for i in M)


def witness(V, E, M):
    vertices = {u for i in M for u in E[i][:2]}
    if vertices != V or 2*len(M) != len(V):
        raise ValueError("invalid matching")
    return value(E, M)


def allowed_parts(V, E, ids):
    """All feasible edges and their connected components."""
    if perfect(V, E, ids) is None:
        return None
    G = nx.Graph()
    G.add_nodes_from(sorted(V))
    allowed = []
    for i in ids:
        u, v, _ = E[i]
        if u in V and v in V:
            if G.has_edge(u, v) or perfect(V-{u, v}, E, ids) is not None:
                allowed.append(i)
                G.add_edge(u, v)
    return [(set(C), tuple(i for i in allowed if E[i][0] in C))
            for C in nx.connected_components(G)]


def partition(V, E, ids, a):
    """Try the Gallai–Edmonds partition after exposing each possible root."""
    for x in sorted(V):
        D = {v for v in V if x != v and perfect(V-{v, x}, E, ids) is not None}
        H = nx.Graph()
        H.add_nodes_from(sorted(D))
        for i in ids:
            u, v, _ = E[i]
            if u in D and v in D:
                H.add_edge(u, v)
        blocks = list(nx.connected_components(H))
        Z = V - D
        if len(blocks) == len(Z) and all(len(b) <= a and len(b) % 2 for b in blocks):
            return sorted(Z), blocks
    return None


def local_totals(V, E, ids):
    """Use only on small pieces or as an exponential test oracle."""
    adj = {u: [] for u in V}
    for i in ids:
        u, v, w = E[i]
        if u in V and v in V:
            adj[u].append((i, v, w))
            adj[v].append((i, u, w))

    @lru_cache(None)
    def visit(A):
        if not A:
            return {0: ()}
        u = min(A)
        found = {}
        for i, v, w in adj[u]:
            if v in A:
                for t, edges in visit(A-{u, v}).items():
                    found.setdefault(t+w, (i,)+edges)
        return found

    answer = visit(frozenset(V))
    visit.cache_clear()
    return answer


def expand_slots(Z, blocks, E, ids):
    """Return a bipartite board and original-edge witnesses for its entries."""
    rows = {x: j for j, x in enumerate(Z)}
    graph, record = [], []
    k, left = len(Z), 0
    for B in blocks:
        bound = (len(B)+1)//2
        options = {}
        for i in ids:
            u, v, c = E[i]
            if v in rows:
                u, v = v, u
            if u not in rows or v not in B:
                continue
            for t, witness_ids in local_totals(B-{v}, E, ids).items():
                options.setdefault((rows[u], t+c), (i,)+witness_ids)
        for (u, c), M in options.items():
            assert 0 <= c <= bound
            graph.append((u, left+c, 0))
            record.append(M)
        for j in range(1, bound+1):
            graph.extend([(k, left+j-1, 1), (k, left+j, 0)])
            record.extend([(), ()])
            k += 1
        left += bound+1
    assert k == left
    return k, graph, record


def slot_totals(V, E, ids, partition_data, *, small=True):
    k, board, record = expand_slots(*partition_data, E, ids)
    if small and k <= 18:
        edges = [(u, k+v, w) for u, v, w in board]
        tables = local_totals(set(range(2*k)), edges, range(len(edges)))
    else:
        tables = bipartite_totals(k, board)
    found = {}
    for t, M in tables.items():
        answer = tuple(a for i in M for a in record[i])
        assert witness(V, E, answer) == t
        found[t] = answer
    return found


def decode(n, E, pins, prefix, sign, *, scale=None, trace=None):
    """Process a single description. Every returned value has a witness."""
    a = local_limit(n) if scale is None else scale
    if not (0 <= prefix <= n and sign in (1, -1) and a > 0):
        raise ValueError("invalid decoder settings")
    V = set(range(n))
    pins = tuple(pins)
    for i in pins:
        u, v, c = E[i]
        if u not in V or v not in V:
            return {}
        V -= {u, v}
    out = {value(E, pins): pins}
    while V:
        parts = allowed_parts(V, E, range(len(E)))
        if parts is None:
            return {}
        remain = set()
        options = []
        for W, ids in parts:
            if len(W) <= a:
                if trace is not None:
                    trace["small"] += 1
                data = local_totals(W, E, ids)
            else:
                blocks = partition(W, E, ids, a)
                if blocks is None:
                    remain.update(W)
                    options.extend(ids)
                    continue
                if trace is not None:
                    trace["slots"] += 1
                data = slot_totals(W, E, ids, blocks)
            out = union_totals(out, data)
        V = remain
        if not V:
            break
        u = min(V)
        if u < prefix:
            if trace is not None:
                trace["ordered"] += 1
            i = min(j for j in options if u in E[j][:2])
            out = union_totals(out, {E[i][2]: (i,)})
            V.difference_update(E[i][:2])
        else:
            if trace is not None:
                trace["optimized"] += 1
            M = perfect(V, E, options, sign)
            assert M is not None
            out = union_totals(out, {value(E, M): M})
            break
    for t, M in out.items():
        assert witness(set(range(n)), E, M) == t
    return out


def all_totals(n, edges, *, cap=None, target=None, stats=None):
    """Enumerate until the indicated target or all possible totals are found."""
    if not isinstance(n, int) or n < 0 or (cap is not None and cap < 0):
        raise ValueError("invalid order or cap")
    first = {}
    for i, (u, v, w) in enumerate(edges):
        if not (0 <= u < n and 0 <= v < n and u != v and w in (0, 1)):
            raise ValueError("invalid edge")
        first.setdefault((min(u, v), max(u, v), w), i)
    E = tuple(first)
    V = set(range(n))
    result = {}
    if stats is None:
        stats = Counter()
    bound = parameters(n).pins
    if cap is not None:
        bound = min(bound, cap)

    def add(table):
        for t, M in table.items():
            result.setdefault(t, tuple(sorted(first[E[i]] for i in M)))

    ids = range(len(E))
    M = perfect(V, E, ids, 1)
    if M is None:
        return {}
    N = perfect(V, E, ids, -1)
    lo, hi = value(E, M), value(E, N)
    add({lo: M, hi: N})

    def done():
        return (len(result) == hi-lo+1 or
                (target is not None and (target in result or target < lo or target > hi)))

    if done():
        return result
    for size in range(bound+1):
        for pins in combinations(ids, size):
            if len({v for i in pins for v in E[i][:2]}) != 2*size:
                continue
            if target is not None and not value(E, pins) <= target <= value(E, pins)+n//2-size:
                continue
            for prefix in range(n+1):
                for sign in (1, -1):
                    stats["trials"] += 1
                    trial = Counter()
                    table = decode(n, E, pins, prefix, sign, trace=trial)
                    stats.update(trial)
                    add(table)
                    if done():
                        return result
                    if not pins and not trial["optimized"] and not trial["ordered"]:
                        # The entire graph was solved by independent regions.
                        stats["all_components"] += 1
                        return result
                    if not table:
                        break
                if not table:
                    break
    return result


def solve(instance, *, cap=None):
    n, target, E = instance["n"], instance["r"], instance["edges"]
    stats = Counter()
    found = all_totals(n, E, target=target, cap=cap, stats=stats)
    if target in found:
        M = found[target]
        assert witness(set(range(n)), E, M) == target
        return {"status": "yes", "matching": M, "stats": dict(stats)}
    if (cap is None or cap >= parameters(n).pins or stats["all_components"] or
            not found or target < min(found) or target > max(found)):
        return {"status": "no", "stats": dict(stats)}
    return {"status": "unknown", "stats": dict(stats)}


if __name__ == "__main__":
    import argparse
    import json

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file")
    parser.add_argument("--cap", type=int)
    args = parser.parse_args()
    with open(args.file, encoding="utf-8") as f:
        print(json.dumps(solve(json.load(f), cap=args.cap), sort_keys=True))
