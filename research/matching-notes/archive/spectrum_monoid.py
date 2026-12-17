"""Two cost monoids of bipartite PMs and certified spectra of repeated copies.

Input has n vertices per shore and triples (row, column, integer price).
A witness is a tuple of original edge IDs ordered by row. Parallel edges work.
The normalized span controls the table size. No call uses an exact-PM oracle.
"""
from collections import defaultdict
from dataclasses import dataclass
from math import gcd

from threshold_lattice import _optimal


@dataclass
class Bounds:
    low: int
    step: int
    width: int
    samples: dict  # normalized cost -> matching

    def repeated(self, count):
        """Return actual-cost YES witnesses and a superset of feasible costs."""
        if count < 0:
            raise ValueError("negative repetition count")
        have = {0: ()}
        for _ in range(count):
            nxt = {}
            for v, path in have.items():
                for u, matching in self.samples.items():
                    if v + u not in nxt:
                        nxt[v + u] = path + (matching,)
            have = nxt
        cap = count * self.width
        lower = generated(self.samples, cap)
        upper = generated([self.width-x for x in self.samples], cap)
        def actual(v):
            return count*self.low + v*self.step
        maybe = {actual(v) for v in lower if cap-v in upper}
        yes = {actual(v): witnesses for v, witnesses in have.items()}
        return yes, maybe

    def guaranteed(self):
        """Sufficient repetitions by the two largest successive differences."""
        if len(self.samples) <= 3:
            return 1
        vals = sorted(self.samples)
        gaps = sorted((b-a for a, b in zip(vals, vals[1:])), reverse=True)
        return gaps[0] + gaps[1] - 1


def generated(coins, limit):
    seen = {0}
    for coin in coins:
        if coin <= 0:
            continue
        for s in range(coin, limit+1):
            if s-coin in seen:
                seen.add(s)
    return seen


def _reduced(n, edges, base):
    # All original edges are indexed by their tail, even after reweighting.
    owner = {edges[e][1]: i for i,e in enumerate(base)}
    arcs = [(i, owner[j], c-edges[base[i]][2], e)
            for e,(i,j,c) in enumerate(edges) if e != base[i]]
    adj = [[] for _ in range(n)]
    for i,j,c,e in arcs:
        adj[i].append(j)
    reach = []
    for s in range(n):
        todo, seen = [s], {s}
        for u in todo:
            for v in adj[u]:
                if v not in seen:
                    todo.append(v)
                    seen.add(v)
        reach.append(seen)
    # Use a separate root in each SCC. Then every reduced arc cost is an
    # integer combination of closed-walk weights, even with signed inputs.
    arcs = [a for a in arcs if a[0] in reach[a[1]]]
    dist = [0 if not any(j < i and i in reach[j] for j in reach[i]) else None
            for i in range(n)]
    for _ in range(n-1):
        for i,j,c,e in arcs:
            if dist[i] is not None and (dist[j] is None or dist[j] > dist[i]+c):
                dist[j] = dist[i]+c
    assert None not in dist
    step = 0
    out = [[] for _ in range(n)]
    for i,j,c,e in arcs:
        val = dist[i]+c-dist[j]
        assert val >= 0
        step = gcd(step, val)
        out[i].append((j, val, e))
    return step, out


def _walks(n, out, step, width, base, keep):
    for root in range(n):
        by_vertex = defaultdict(dict)
        by_vertex[root][0] = ()
        queue = [(root,0)]
        for u,budget in queue:
            path = by_vertex[u][budget]
            for v,c,e in out[u]:
                b = budget + c//step
                if b <= width and b not in by_vertex[v]:
                    by_vertex[v][b] = path+((u,v,e),)
                    queue.append((v,b))
        for path in by_vertex[root].values():
            trace, index, stack = [root], {root:0}, []
            for u,v,e in path:
                assert trace[-1] == u
                stack.append((u,e))
                if v not in index:
                    index[v] = len(trace)
                    trace.append(v)
                    continue
                p = index[v]
                flip = list(base)
                for a,f in stack[p:]:
                    flip[a] = f
                keep(tuple(flip))
                for a in trace[p+1:]:
                    index.pop(a)
                del trace[p+1:]
                del stack[p:]
            assert not stack


def bounds(n, edges):
    """None iff no perfect matching. Otherwise samples generate both monoids."""
    edges = list(edges)
    if n < 0 or any(not(0 <= i < n and 0 <= j < n and isinstance(c,int))
                    for i,j,c in edges):
        raise ValueError("invalid graph")
    left = _optimal(n,edges)
    if left is None:
        return None
    neg = [(i,j,-c) for i,j,c in edges]
    right = _optimal(n,neg)
    def cost(pm):
        return sum(edges[i][2] for i in pm)
    low, high = cost(left), cost(right)
    if low == high:
        return Bounds(low, 1, 0, {0:left})
    step, plus = _reduced(n, edges, left)
    g, minus = _reduced(n, neg, right)
    assert step == g > 0 and (high-low) % step == 0
    width = (high-low)//step
    answer = Bounds(low,step,width,{0:left,width:right})
    def keep(pm):
        c = cost(pm)-low
        assert 0 <= c <= high-low and c % step == 0
        answer.samples.setdefault(c//step,pm)
    _walks(n,plus,step,width,left,keep)
    _walks(n,minus,step,width,right,keep)
    # A monotone interpolation between the extreme matchings. This may
    # decrease the guaranteed number of copies; it cannot invalidate a bound.
    owner = {edges[e][1]: i for i,e in enumerate(left)}
    live = list(left)
    for i in range(n):
        j = i
        while live[j] != right[j]:
            live[j] = right[j]
            j = owner[edges[right[j]][1]]
        keep(tuple(live))
    return answer
