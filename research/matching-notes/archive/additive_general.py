"""Deterministic additive approximation to the entire general PM spectrum.

API: approximate(n, E, gap), n vertices 0..n-1, E indexed list (u,v,w).
Self-loops are ignored and parallel edges allowed. Requires networkx.
Output maps actual costs to witness tuples of original edge IDs. Both extrema
are returned if there is a PM. No true cost is hidden in a gap > gap.
With ranks=k, both ends of every cluster also have their first k distinct
values certified. A cluster splits at every gap strictly larger than gap.
Time (2+n+m)**O(k+(n/gap)**2) bit operations. gap=1 gives the exact spectrum.
"""
from itertools import combinations
import networkx as nx
if __package__:
    from .augment_dual import dual
    from .general_cut import choose
else:
    from augment_dual import dual
    from general_cut import choose


def _extreme(n, E, sign):
    g = nx.Graph()
    g.add_nodes_from(range(n))
    for j, (u, v, w) in enumerate(E):
        if not g.has_edge(u,v) or g[u][v]["weight"] < sign*w:
            g.add_edge(u,v,weight=sign*w,eid=j)
    M = nx.max_weight_matching(g, maxcardinality=True)
    if 2*len(M)!=n:
        return None
    return tuple(sorted(g[u][v]["eid"] for u,v in M))


def _middle(E, A, B, goal):
    M = set(A)
    val = sum(E[e][2] for e in M)
    old = {x:e for e in A for x in E[e][:2]}
    new = {x:e for e in B for x in E[e][:2]}
    for e in sorted(set(A)-set(B)):
        if e not in M:
            continue
        a,b,c = E[e]
        M.remove(e)
        val -= c
        while True:
            f = new[a]
            u,v,c = E[f]
            z = u^v^a
            if z != b:
                g = old[z]
                i,j,d = E[g]
                M.remove(g)
                val -= d
                a = i^j^z
            M.add(f)
            val += c
            if val == goal:
                return M
            if z == b:
                break
    raise AssertionError("inconsistent endpoints")


def _extend(n,E,sample,ranks):
    """Find costs of optimal completions with <=2*(ranks-1) pinned edges."""
    for k in range(1,min(n//2,2*(ranks-1))+1):
        for F in combinations(range(len(E)),k):
            U={v for e in F for v in E[e][:2]}
            if len(U)!=2*k:
                continue
            D={v:i for i,v in enumerate(sorted(set(range(n))-U))}
            ids=[e for e,(u,v,w) in enumerate(E) if u in D and v in D]
            reduced=[(D[E[e][0]],D[E[e][1]],E[e][2]) for e in ids]
            for sign in (-1,1):
                H=_extreme(len(D),reduced,sign)
                if H is None:
                    break
                W=tuple(sorted(F+tuple(ids[j] for j in H)))
                sample.setdefault(sum(E[e][2] for e in W),W)


def unresolved_intervals(samples,gap,ranks=1):
    """Closed intervals containing every still possible unreported cost.

    Call with the same gap and ranks used by approximate. Values returned
    with witnesses are independently certified, including inside intervals.
    """
    clusters=[]
    for x in sorted(samples):
        if not clusters or x-clusters[-1][-1]>gap:
            clusters.append([])
        clusters[-1].append(x)
    return [(C[ranks-1]+1,C[-ranks]-1) for C in clusters
            if len(C)>=2*ranks and C[ranks-1]+1<C[-ranks]]


def approximate(n, edges, gap, stats=None, ranks=1):
    if type(n) is not int or n<0 or type(gap) is not int or gap<1:
        raise ValueError("n >= 0 and integer gap >= 1 required")
    if type(ranks) is not int or ranks<1:
        raise ValueError("positive integer ranks required")
    edges = tuple(edges)
    if any(not (0<=u<n and 0<=v<n and w in (0,1)) for u,v,w in edges):
        raise ValueError("bad vertex or cost")
    if stats is None:
        stats = {}
    stats.update(calls=0, depth=0, attempts=0, splits=0, branches=0,
                 point=0, chain=0, odd=0, small=0)

    def rec(V, level):
        stats["calls"] += 1
        stats["depth"] = max(level,stats["depth"])
        N = len(V)
        if N % 2:
            return {}
        if N == 0:
            return {0:()}
        order = sorted(V)
        index = {v:i for i,v in enumerate(order)}
        ids = [e for e,(u,v,_) in enumerate(edges)
               if u!=v and u in V and v in V]
        E = [(index[edges[e][0]],index[edges[e][1]],edges[e][2]) for e in ids]
        A = _extreme(N,E,-1)
        if A is None:
            return {}
        B = _extreme(N,E,1)
        def weight(M):
            return sum(E[e][2] for e in M)
        sample = {weight(A):A,weight(B):B}
        while True:
            vals = sorted(sample)
            hit = next(((a,b) for a,b in zip(vals,vals[1:]) if b-a>gap),None)
            if hit is None:
                if ranks>1 and gap>1 and len(sample)<max(vals)-min(vals)+1:
                    _extend(N,E,sample,ranks)
                return {w:tuple(ids[e] for e in W) for w,W in sample.items()}
            a,b = hit
            stats["attempts"] += 1
            M = _middle(E,sample[a],sample[b],(a+b)//2)
            if 2*len(M)==N:
                sample[weight(M)] = tuple(sorted(M))
                continue
            C = [(u,v,int(e not in M)) for e,(u,v,_) in enumerate(E)]
            y,z,W = dual(N,C,M)
            w = weight(W)
            if a<w<b:
                sample[w] = tuple(sorted(W))
                continue
            L = len(set(W)-M)
            assert 2*L >= b-a-1
            S,cap,kind = choose(N,y,z,L)
            stats["splits"] += 1
            stats[kind] += 1
            X = {order[i] for i in S}
            cut = [e for e in ids if (edges[e][0] in X)!=(edges[e][1] in X)]
            cap = min(cap,len(X),N-len(X),len(cut))
            result = {}
            for k in range(len(X)%2,cap+1,2):
                for F in combinations(cut,k):
                    U = {v for e in F for v in edges[e][:2]}
                    if len(U) != 2*k:
                        continue
                    stats["branches"] += 1
                    P = rec(X-U,level+1)
                    if not P:
                        continue
                    Q = rec(V-X-U,level+1)
                    shift = sum(edges[e][2] for e in F)
                    for i,H in P.items():
                        for j,K in Q.items():
                            result.setdefault(i+j+shift,tuple(sorted(H+K+F)))
            assert result
            return result

    return rec(set(range(n)),0)
