"""Section 42. Sparse 0/1 weights preserving the parity difference from a base.

Given a bipartite graph, a perfect matching and a set of its pairs meeting
all cycles with nonzero weight modulo 4, construct the parity weights.
For instances missing a residue, the returned total is bounded on every
perfect matching by k*(4+6*k*k). No search for the set is needed here.
"""
from collections import deque

from mod_four import _blocks, _validate


def _reach(adj, start):
    """Minimum number of entries into external points per vertex and residue."""
    dist = [[None]*4 for _ in adj]
    dist[start][0] = 0
    queue = deque([(start,0)])
    while queue:
        u,r = queue.popleft()
        for v,t,charge in adj[u]:
            s = (r+t)%4
            d = dist[u][r]+charge
            if dist[v][s] is None or dist[v][s]>d:
                dist[v][s] = d
                (queue.append if charge else queue.appendleft)((v,s))
    return dist


def _phase(S):
    if len(S)==1:
        return next(iter(S))%2
    if len(S)==3:
        return next(r%2 for r in range(4) if r not in S)
    if len(S)==2:
        for r in S:
            if (r+1)%4 in S:
                return r%2
        return min(S)%2
    raise ValueError('the shortest paths realize all residues')


def sparse_parity(n, edges, base, deleted):
    """base[i] is the edge ID in row i. deleted contains row numbers."""
    edges = tuple(edges)
    _validate(n,edges)
    base,Z = tuple(base),frozenset(deleted)
    if (not Z<=set(range(n)) or len(base)!=n or any(
            e<0 or e>=len(edges) or edges[e][0]!=i for i,e in enumerate(base))
            or len({edges[e][1] for e in base})!=n):
        raise ValueError('invalid base or deleted set')
    owner = {edges[e][1]:i for i,e in enumerate(base)}
    arcs = [(u,owner[v],(w-edges[base[u]][2])%4) for u,v,w in edges]
    blocks = _blocks(n,arcs,Z,4)
    if blocks is None:
        raise ValueError('a nonzero cycle avoids the given set')
    # All internal arcs of each block become zero via p.
    groups = blocks+[frozenset([v]) for v in sorted(Z)]
    slot = {v:j for j,S in enumerate(groups) for v in S}
    inside = [[] for _ in range(n)]
    for u,v,w in arcs:
        if u not in Z and slot[u]==slot[v]:
            inside[u].append((v,w))
    p = [0]*n
    for B in blocks:
        s = min(B)
        seen,queue = {s},[s]
        for u in queue:
            for v,w in inside[u]:
                if v not in seen:
                    seen.add(v)
                    queue.append(v)
                    p[v] = (p[u]+w)%4
        assert B==seen

    fwd = [[] for _ in groups]
    rev = [[] for _ in groups]
    for u,v,w in arcs:
        a,b = slot[u],slot[v]
        if a==b:
            continue
        c = (w+p[u]-p[v])%4
        fwd[a].append((b,c,int(v in Z)))
        rev[b].append((a,-c,int(u in Z)))

    # One-way arcs between original SCCs cause no problem. An eligible
    # root and a block must be mutually reachable.
    best = [None]*len(groups)
    for i in sorted(Z):
        F,R = _reach(fwd,slot[i]),_reach(rev,slot[i])
        for a in range(len(blocks)):
            d = min((x for x in F[a] if x is not None),default=None)
            e = min((x for x in R[a] if x is not None),default=None)
            if d is not None and e is not None:
                if best[a] is None or best[a][0]>d+e:
                    best[a] = d+e,{r for r,x in enumerate(F[a]) if x==d}
    phase = [0 if q is None else _phase(q[1]) for q in best]
    for i in range(n):
        p[i] += phase[slot[i]]
    return tuple((w+p[u]-p[v])%2 for u,v,w in arcs)
