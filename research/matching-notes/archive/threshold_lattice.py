"""Bipartite matching. Simultaneous integer affine generators for every cost cap.

n is the size of each shore. Edges are (i,j,w) with arbitrary integer w,
0 <= i,j < n, in input order. A matching is a tuple of input edge indices,
ordered by left endpoints. The public function is generators(n, edges).
"""
from math import gcd

from rank_cut import distances
from one_hit import Result


def _optimal(n, edges):
    """Unit-capacity minimum-cost flow by successive shortest augmentations."""
    size = 2*n + 2
    src, sink = 2*n, 2*n+1
    residual = []

    def put(u,v,c):
        residual.extend(([u,v,c,1],[v,u,-c,0]))

    for i,j,c in edges:
        put(i,n+j,c)
    for i in range(n):
        put(src,i,0)
        put(n+i,sink,0)
    for _ in range(n):
        dist,pred = distances(size,residual,src)
        if dist[sink] is None:
            return None
        v = sink
        while v!=src:
            a = pred[v]
            residual[a][3] -= 1
            residual[a^1][3] += 1
            v = residual[a][0]
    ans = [-1]*n
    for i,(u,_,_) in enumerate(edges):
        if residual[2*i+1][3]:
            ans[u] = i
    return tuple(ans)


def _paths(n, edges, start, reverse=False):
    """Shortest paths in a graph without negative cycles, including edge IDs."""
    arcs = [(v,u,c,1) if reverse else (u,v,c,1) for u,v,c,_ in edges]
    d,_ = distances(n,arcs,start)
    tight = [[] for _ in range(n)]
    for (u,v,c,_),(_,_,_,e) in zip(arcs,edges):
        if d[u] is not None and d[u]+c == d[v]:
            tight[u].append((v,e))
    queue, paths = [start], {start:()}
    for u in queue:
        for v,e in tight[u]:
            if v not in paths:
                paths[v] = ((e,)+paths[u] if reverse else paths[u]+(e,))
                queue.append(v)
    return paths


def generators(n, edges):
    """Sorted list (price, matching). Any prefix generates its entire lattice."""
    edges = list(edges)
    if n<0 or any(not(0<=i<n and 0<=j<n and isinstance(w,int)) for i,j,w in edges):
        raise ValueError("invalid bipartite instance")
    base = _optimal(n,edges)
    if base is None:
        return []
    owner = {edges[e][1]:u for u,e in enumerate(base)}
    arcs = [(u,owner[v],w-edges[base[u]][2],i) for i,(u,v,w) in enumerate(edges)
            if base[u]!=i]
    samples = {base}

    def insert(root, walk):
        # Split the closed walk into simple directed cycles, retaining each
        # cycle separately. Every extracted cycle has nonnegative cost.
        trace, stack, pos = [root], [], {root:0}
        for e in walk:
            u,v,_ = edges[e]
            assert u==trace[-1]
            dest = owner[v]
            stack.append(e)
            if dest not in pos:
                pos[dest] = len(trace)
                trace.append(dest)
                continue
            k = pos[dest]
            witness = list(base)
            for j in stack[k:]:
                witness[edges[j][0]] = j
            samples.add(tuple(witness))
            for x in trace[k+1:]:
                del pos[x]
            del trace[k+1:]
            del stack[k:]
        assert not stack and trace==[root]

    for r in range(n):
        out = _paths(n,arcs,r)
        back = _paths(n,arcs,r,True)
        for u in out:
            if u in back:
                insert(r,out[u]+back[u])
        for u,v,_,e in arcs:
            if u in out and v in back:
                insert(r,out[u]+(e,)+back[v])
    return sorted((sum(edges[e][2] for e in M),M) for M in samples)


def exact(n, edges, target):
    """Use both thresholds and weight congruences. Never infer NO from a miss."""
    edges = list(edges)
    for sign in (1,-1):
        pool = generators(n,[(u,v,sign*w) for u,v,w in edges])
        if not pool or pool[0][0] > sign*target:
            return Result("NO",reason="outside the interval")
        anchor = pool[0][0]
        step = 0
        for cost,M in pool:
            if cost==sign*target:
                return Result("YES",M)
            if cost>sign*target:
                break
            step = gcd(step,cost-anchor)
        if step==0 or (sign*target-anchor)%step:
            return Result("NO",reason="threshold lattice")
    return Result("undecided")


def first_outside(n, edges, labels, target, modulus=0):
    """Minimum price of a matching with label sum unequal to target modulo q.

    modulus=0 means ordinary integer inequality. Return (price, matching)
    or None. The prices and labels need not be polynomially bounded.
    """
    for price,M in generators(n,edges):
        delta = sum(labels[e] for e in M)-target
        if (delta % modulus if modulus else delta):
            return price,M
    return None
