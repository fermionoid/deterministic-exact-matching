"""Fixed-root two-hole spectra using the acyclic graph of single ports.

Reference implementation. Barrier discovery and bounded-span spectra use
enumeration from verify_port_peel. Structural tests ignore all prices.
Every witness is a tuple of indices into the caller's original edge list.
"""
from collections import Counter
from functools import lru_cache
from graphlib import TopologicalSorter
from itertools import combinations

from verify_port_peel import barriers, oracle


def _sum(rows, limit):
    """Independent sums on disjoint vertex sets, optionally saturated."""
    result = {0: ()}
    for row in rows:
        nxt = {}
        for a, left in result.items():
            for b, right in row.items():
                nxt.setdefault(a+b, left+right)
                if len(nxt) == limit:
                    break
            if len(nxt) == limit:
                break
        result = nxt
    return result


def _union(dst, src, limit):
    for cost, matching in src.items():
        if len(dst) == limit:
            break
        dst.setdefault(cost, matching)


def reference_dag(V, edges, y, stats=None, limit=None):
    """Return x -> {cost: witness} for every x other than y.

    V is an iterable of integer vertices. The graph must be bicritical.
    Parallel edges are distinguished, loops ignored. If limit is supplied
    each output contains min(limit, number of distinct costs) entries.
    """
    if stats is None:
        stats = Counter()
    if limit is not None and (not isinstance(limit, int) or limit <= 0):
        raise ValueError("limit must be a positive integer")
    V = frozenset(V)
    edges = tuple(edges)
    if len(V) < 4 or len(V) % 2 or y not in V:
        raise ValueError("expected an even vertex set of size >= 4 containing y")
    if any(u not in V or v not in V for u, v, w in edges):
        raise ValueError("unknown endpoint")
    ids = tuple(i for i, (u, v, _) in enumerate(edges) if u != v)
    E = tuple(edges[i] for i in ids)
    feasible = oracle(V, [(u, v, 0) for u, v, _ in E])
    if not all(feasible(V-{u, v}) for u, v in combinations(V, 2)):
        raise ValueError("not bicritical")
    tab = barriers(V, E)
    choices, all_ports = {}, {}
    for x in sorted(V-{y}):
        cuts = tab.get((x, y), ())
        # Test the stronger assertion on all possible dependencies, even
        # though only one minimal shore per x is needed in the recurrence.
        all_ports[x] = sorted({p for A, P, R in cuts for p in R
                               if feasible((A-{x}) | {p})})
        stats["all arcs"] += len(all_ports[x])
        if cuts:
            A, P, R = min(cuts, key=lambda t: (len(t[0]), sorted(t[0]), sorted(t[1])))
            assert all((x, r) not in tab for r in R)
            ports = sorted(p for p in R if feasible((A-{x}) | {p}))
            assert len(ports) >= 2
            choices[x] = A, ports

    # x depends on p. graphlib accepts dependencies rather than successors.
    order = list(TopologicalSorter(all_ports).static_order())
    depth = {}
    for x in order:
        depth[x] = max((1+depth[p] for p in all_ports[x]), default=0)
    stats["depth"] = max(stats["depth"], max(depth.values()))

    @lru_cache(None)
    def components(U):
        """Connected components of edges usable in a PM of H[U]."""
        assert feasible(U)
        nbr = {v: set() for v in U}
        for u, v, _ in E:
            if u in U and v in U and feasible(U-{u, v}):
                nbr[u].add(v)
                nbr[v].add(u)
        parts = []
        while nbr:
            seq = [min(nbr)]
            part = set(seq)
            for u in seq:
                for v in nbr.pop(u):
                    if v not in part:
                        part.add(v)
                        seq.append(v)
            assert len(part) % 2 == 0
            parts.append(frozenset(part))
        return tuple(parts)

    # Only invoked on a usable component of a channel leaf or a single
    # opening. No weighted call is made on a general two-hole state.
    weighted = oracle(V, E)

    @lru_cache(None)
    def small(W):
        stats["bounded calls"] += 1
        values = weighted(W)
        assert values
        stats["max bounded span"] = max(stats["max bounded span"],
                                        max(values)-min(values))
        row = {}
        for cost, matching in values.items():
            row[cost] = tuple(ids[i] for i in matching)
            if len(row) == limit:
                break
        return row

    table = {}
    for x in order:
        groups = components(V-{x, y})
        stats["component rows"] += len(groups)
        if x not in choices:
            stats["leaves"] += 1
            table[x] = {W: small(W) for W in groups}
            continue
        A, ports = choices[x]
        stats["nonleaves"] += 1
        dest = table[x] = {W: {} for W in groups}
        owner = {u: W for W in groups for u in W}
        for p in ports:
            stats["chosen arcs"] += 1
            rows = {W: [] for W in groups}
            seen = set()

            def put(U, row):
                W = owner[min(U)]
                # A local usable edge extends across the other independent
                # factors to a PM of H-x-y, so it lies in a single W.
                assert U <= W and seen.isdisjoint(U) and row
                seen.update(U)
                rows[W].append(row)

            opening = components((A-{x}) | {p})
            stats["split openings"] += len(opening) > 1
            for U in opening:
                put(U, small(U))
            removed = 0
            for U, row in table[p].items():
                # Every PM of H-p-y closes A. Discard these components
                # entirely, even when their price sets are nontrivial.
                if U <= A:
                    removed += 1
                    stats["discarded"] += 1
                    stats["discarded variable"] += len(row) > 1
                else:
                    assert U.isdisjoint(A)
                    put(U, row)
            stats["split closures"] += removed > 1
            assert seen == V-{x, y}
            for W in groups:
                stats["merged factors"] += len(rows[W]) > 1
                _union(dest[W], _sum(rows[W], limit), limit)
    return {x: _sum(factors.values(), limit) for x, factors in table.items()}
