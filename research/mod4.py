"""Bipartite perfect matching modulo 4. Research implementation, awaiting review.

Each side has n vertices numbered 0,...,n-1. Input triples are (row, col, label).
Parallel edges and negative integer labels are allowed. The key structural
claim and the (extremely large) constant are in mod4.md. Correctness below
the large-instance cutoff needs no structural claim. Time in the SCC search
is n**O(1+t), where t is the smallest odd-cycle transversal of the auxiliary
digraph. Use this version to reproduce small tests, not as a scalability claim.
"""
from heapq import heappop, heappush
from itertools import combinations, product

from mod3 import _matching, _components


def _contract(n, edges, ref):
    """Arc endpoints are row numbers. Vertex i stands for (i, ref[i].col)."""
    mate = {e[1]: i for i, e in enumerate(ref)}
    adj = [[] for _ in range(n)]
    for e in edges:
        i, j, w = e
        adj[i].append((mate[j], (w - ref[i][2]) % 4, e))
    return adj


def _shortest_odd(adj, lengths):
    """Minimum positive-length odd cycle via the parity double cover."""
    n = len(adj)
    best, cycle = sum(lengths) + 1, None
    for s in range(n):
        dist = [best] * (2*n)
        prev = [None] * (2*n)
        dist[2*s] = 0
        queue = [(0, 2*s)]
        while queue:
            d, node = heappop(queue)
            if d != dist[node]:
                continue
            if node == 2*s+1:
                best, cycle = d, []
                while node != 2*s:
                    node, e = prev[node]
                    cycle.append(e)
                break
            step = d + lengths[node//2]
            if step >= best:
                continue
            for j, g, e in adj[node//2]:
                nxt = 2*j + ((node ^ g) & 1)
                if step < dist[nxt]:
                    dist[nxt], prev[nxt] = step, (node, e)
                    heappush(queue, (step, nxt))
    if cycle is not None:
        cycle.reverse()
        assert len({e[0] for e in cycle}) == len(cycle)
    return cycle


def _cutoff(n):
    """Return the proof threshold only if it is at most n, with capped arithmetic."""
    x = 256
    for _ in range(128):
        if x >= n.bit_length():
            return None
        x = 1 << x
    return x


def _large_packing(adj, bound):
    """Multiplicative weights. A true return certifies packing mass >= bound.

    If it returns false, the optimum fractional packing has mass < 3*bound.
    Called only for n at least the cutoff in the proof.
    """
    n = len(adj)
    load = [0] * n
    for _ in range(n*n):
        cycle = _shortest_odd(adj, [1 << x for x in load])
        if cycle is None:
            return False
        for row, _, _ in cycle:
            load[row] += 1
    return n*n >= bound * max(load)


def _analyze(adj, removed):
    """None if an odd cycle remains, True if gain 2 is found, else SCCs and potentials."""
    n = len(adj)
    out = [{j for j, _, _ in adj[i] if j not in removed} if i not in removed
           else set() for i in range(n)]
    cc = [block for block in _components(out) if block[0] not in removed]
    which = {v: k for k, group in enumerate(cc) for v in group}
    order = [[] for _ in cc]
    indeg = [0] * len(cc)
    pi = {}
    even_nonzero = False
    for k, group in enumerate(cc):
        queue = [group[0]]
        pi[group[0]] = 0
        for i in queue:
            for j, gain, _ in adj[i]:
                if j in removed:
                    continue
                if which[j] != k:
                    order[k].append(which[j])
                    indeg[which[j]] += 1
                    continue
                proposed = (pi[i]+gain) % 4
                if j not in pi:
                    pi[j] = proposed
                    queue.append(j)
                elif (pi[j]-proposed) % 2:
                    return None
                elif pi[j] != proposed:
                    even_nonzero = True
    if even_nonzero:
        return True
    topo = [k for k, val in enumerate(indeg) if val == 0]
    for k in topo:
        for j in order[k]:
            indeg[j] -= 1
            if not indeg[j]:
                topo.append(j)
    assert len(topo) == len(cc)
    return [cc[k] for k in topo], pi


def _block_dp(adj, removed, groups, pi):
    """Process sources from removed, then SCCs, then sinks at removed.

    State records occupied future columns and the total gain of edges already
    selected. A removed row is a source, its matched column a sink.
    """
    sinks = frozenset(removed)
    states = {(frozenset(), 0)}
    for i in sorted(removed):
        states = {(pending | {j}, (total+gain) % 4)
                  for pending, total in states for j, gain, _ in adj[i] if j not in pending}
    for group in groups:
        inside = frozenset(group)
        exits = {i: [(j, g) for j, g, _ in adj[i] if j not in inside] for i in group}
        available = [i for i in group if exits[i]]
        new = set()
        cache = {}
        for pending, total in states:
            incoming = pending & inside
            elsewhere = pending - incoming
            for depart in combinations(available, len(incoming)):
                key = incoming, depart
                if key not in cache:
                    rows = [v for v in group if v not in depart]
                    col = {v: j for j, v in enumerate(v for v in group if v not in incoming)}
                    support = {(a, col[j]) for a, i in enumerate(rows)
                               for j, _, _ in adj[i] if j in col}
                    cache[key] = None
                    if _matching(len(rows), support) is not None:
                        cache[key] = (sum(pi[j] for j in col) - sum(pi[i] for i in rows)) % 4
                internal = cache[key]
                if internal is None:
                    continue
                for choice in product(*(exits[i] for i in depart)):
                    dest = {j for j, _ in choice}
                    if len(dest) == len(choice) and not dest & elsewhere:
                        new.add((elsewhere | dest, (total + internal + sum(g for _, g in choice)) % 4))
        states = new
    return (sinks, 2) in states


def _disjoint_shortcut(adj):
    """Find up to three vertex-disjoint odd cycles. A repeated sign suffices."""
    used = set()
    seen = set()
    for _ in range(3):
        rem = [[arc for arc in row if arc[0] not in used] if i not in used else []
               for i, row in enumerate(adj)]
        cycle = _shortest_odd(rem, [1]*len(adj))
        if cycle is None:
            return False
        gain = sum(next(g for _, g, e in adj[edge[0]] if e == edge) for edge in cycle) % 4
        if gain in seen:
            return True
        seen.add(gain)
        used.update(e[0] for e in cycle)
    raise AssertionError("three odd residues repeat a sign")


def _gain_two(adj):
    n = len(adj)
    gains = {(i, j, g) for i, row in enumerate(adj) for j, g, _ in row}
    # Always safe shortcuts, even if many odd cycles are present.
    if any((i == j and g == 2) or (i != j and (j, i, (2-g) % 4) in gains)
           for i, j, g in gains):
        return True
    if _disjoint_shortcut(adj):
        return True
    bound = _cutoff(n)
    if bound is not None and _large_packing(adj, bound):
        return True
    for size in range(n+1):
        for deleted in combinations(range(n), size):
            removed = set(deleted)
            data = _analyze(adj, removed)
            if data is True:
                return True
            if data is not None:
                groups, pi = data
                return _block_dp(adj, removed, groups, pi)
    raise AssertionError("all vertices hit every odd cycle")


def feasible(n, edges, target):
    """Return whether a perfect matching with sum congruent to target exists."""
    if n < 0:
        raise ValueError("negative part size")
    labels = {}
    for i, j, w in edges:
        if not (0 <= i < n and 0 <= j < n):
            raise ValueError("endpoint outside the bipartition")
        labels.setdefault((i, j, w % 4), (i, j, w))
    edges = list(labels.values())
    one = {e[:2]: e for e in edges}
    mate = _matching(n, one)
    if mate is None:
        return False
    ref = [one[i, j] for i, j in enumerate(mate)]
    if (target - sum(e[2] for e in ref)) % 2:
        cycle = _shortest_odd(_contract(n, edges, ref), [1]*n)
        if cycle is None:
            return False
        for e in cycle:
            ref[e[0]] = e
    if (target - sum(e[2] for e in ref)) % 4 == 0:
        return True
    return _gain_two(_contract(n, edges, ref))


def residues(n, edges):
    """All attainable residues, as a subset of {0,1,2,3}."""
    edges = list(edges)
    return {k for k in range(4) if feasible(n, edges, k)}


def find_matching(n, edges, target):
    """Self-reduce to feasible(); return original edge triples, or None."""
    edges = [tuple(e) for e in edges]
    if not feasible(n, edges, target):
        return None
    answer = []
    remaining = list(range(n))
    for i in range(n):
        for a, b, w in edges:
            if a != i or b not in remaining:
                continue
            index = {v: j for j, v in enumerate(v for v in remaining if v != b)}
            rest = ((u-i-1, index[v], c) for u, v, c in edges if u > i and v in index)
            if feasible(n-i-1, rest, target-w):
                remaining.remove(b)
                answer.append((a, b, w))
                target -= w
                break
        else:
            raise AssertionError("failed to extend feasible prefix")
    assert target % 4 == 0
    return answer
