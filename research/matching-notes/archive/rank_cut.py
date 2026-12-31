"""A two-potential cut, with a small-instance implementation of the rank DP.

The cut algorithm is polynomial. This reference version constructs representations
by listing bases, which is XP. Section 13 replaces that part by two kernelization
steps and rational representations to obtain single-exponential dependence on k.
Input: N vertices on each side, edges (left_index, right_index, red_bit), both
sides indexed 0..N-1. Witness entries are indices in this list.
"""
from dataclasses import dataclass
from itertools import combinations

from one_hit import Result


@dataclass(frozen=True)
class Cut:
    potential: tuple
    side: tuple
    k: int
    offset: int
    labels: tuple


def matching(large, small, edges):
    """Match every vertex in small to a distinct large vertex, or return None.
    edges has entries (large endpoint, small endpoint, original edge index).
    """
    adj = {v:[] for v in small}
    for u,v,i in edges:
        if u in large and v in adj:
            adj[v].append((u,i))
    owner = {}

    def augment(root):
        pending, via, prev = [root], {}, {}
        while pending:
            v = pending.pop()
            for u,i in adj[v]:
                if u in via:
                    continue
                via[u] = v,i
                if u not in owner:
                    while True:
                        owner[u] = via[u]
                        v = via[u][0]
                        if v==root:
                            return True
                        u = prev[v]
                w = owner[u][0]
                prev[w] = u
                pending.append(w)
        return False

    for v in sorted(small):
        if not augment(v):
            return None
    return tuple(i for _,i in owner.values())


def distances(size, graph, start=None):
    """Shortest distances with negative edges and no negative cycle."""
    dist = [0 if start is None or u==start else None for u in range(size)]
    pred = [None]*size
    for _ in range(size):
        changed = False
        for i,(u,v,c,cap) in enumerate(graph):
            if cap and dist[u] is not None and (dist[v] is None or dist[u]+c<dist[v]):
                dist[v],pred[v],changed = dist[u]+c,i,True
        if not changed:
            return dist,pred
    raise ArithmeticError("negative residual cycle")


def best_cut(N, edges):
    """Return a minimum-k cut, or None if the bipartite graph has no PM."""
    if N<0 or any(not (0<=i<N and 0<=j<N and c in (0,1)) for i,j,c in edges):
        raise ValueError("bad graph")
    if N==0:
        return Cut((),(),0,0,())
    if matching(set(range(N)),set(range(N)),
                [(i,j,t) for t,(i,j,_) in enumerate(edges)]) is None:
        return None
    size, src, sink = 4*N+2,4*N,4*N+1
    graph = []

    def arc(u,v,c,cap):
        graph.extend(([u,v,c,cap],[v,u,-c,0]))

    for i,j,c in edges:
        arc(N+j,i,c,2*N+1)
        arc(2*N+i,3*N+j,-c,2*N+1)
    for i in range(2*N):
        arc(i,2*N+i,1,2*N+1)
        arc(2*N+i,i,0,2*N+1)
        supply, demand = (2*N+i,i) if i<N else (i,2*N+i)
        arc(src,supply,0,1)
        arc(demand,sink,0,1)
    for _ in range(2*N):
        dist,pred = distances(size,graph,src)
        if dist[sink] is None:
            return None
        v = sink
        while v!=src:
            i = pred[v]
            graph[i][3] -= 1
            graph[i^1][3] += 1
            v = graph[i][0]
    dist,_ = distances(size,graph)
    a = tuple(dist[:2*N])
    side = tuple(dist[2*N+i]-a[i] for i in range(2*N))
    k = sum(side[:N])-sum(side[N:])
    offset = sum(a[:N])-sum(a[N:])
    labels = tuple(c-a[i]+a[N+j] for i,j,c in edges)
    if (not all(x in (0,1) for x in side)
            or not all(0<=d<=side[i]-side[N+j] for (i,j,_),d in zip(edges,labels))):
        raise ArithmeticError("invalid dual potential")
    return Cut(a,side,k,offset,labels)


# Small-instance exact representation. This part has no claimed FPT bound.
P = 1000000007


def echelon(rows, cols):
    a = [list(row) for row in rows]
    pivots = []
    for j in range(cols):
        k = len(pivots)
        t = next((i for i in range(k,len(a)) if a[i][j]%P),None)
        if t is None:
            continue
        a[k],a[t] = a[t],a[k]
        inv = pow(a[k][j],-1,P)
        a[k] = [x*inv%P for x in a[k]]
        for i in range(len(a)):
            if i!=k and a[i][j]:
                a[i] = [(x-a[i][j]*y)%P for x,y in zip(a[i],a[k])]
        pivots.append(j)
    return a,pivots


def expose_rep(large,small,inside,k):
    """Construct the dual of a transversal matroid via explicit basis tests."""
    ids = sorted(large)
    columns = {v:i for i,v in enumerate(ids)}
    rows = {v:i for i,v in enumerate(sorted(small))}
    endpoints = {i:(rows[v],columns[u]) for u,v,i in inside}
    h = len(small)
    matrix = [[0]*len(ids) for _ in range(h)]
    locked = []

    def nonsingular(cols):
        return len(echelon([[row[j] for j in cols] for row in matrix],h)[1])==h

    for left in combinations(ids,k):
        cover = set(ids)-set(left)
        M = matching(cover,small,inside)
        if M is None:
            continue
        cols = tuple(columns[u] for u in sorted(cover))
        locked.append(cols)
        if nonsingular(cols):
            continue
        limit = h*len(locked)+1
        if limit>=P:
            raise ValueError("too many bases for reference field")
        for _ in range(limit):
            for i in M:
                r,j = endpoints[i]
                matrix[r][j] = (matrix[r][j]+1)%P
            if all(nonsingular(t) for t in locked):
                break
        else:
            raise ArithmeticError("basis interpolation failed")
    if not locked:
        return None
    a,pivot = echelon(matrix,len(ids))
    free = [j for j in range(len(ids)) if j not in pivot]
    assert len(free)==k
    dual = [[0]*k for _ in ids]
    for t,j in enumerate(free):
        dual[j][t] = 1
        for i,p in enumerate(pivot):
            dual[p][t] = -a[i][j]%P
    return dict(zip(ids,dual))


def insert(basis, vector):
    """Use the largest nonzero coordinate as pivot."""
    v = dict(vector)
    while v:
        p = max(v)
        if p not in basis:
            inv = pow(v[p],-1,P)
            basis[p] = {i:x*inv%P for i,x in v.items()}
            return True
        coeff = v[p]
        for i,x in basis[p].items():
            a = (v.get(i,0)-coeff*x)%P
            if a:
                v[i] = a
            else:
                v.pop(i,None)
    return False


def wedge(vec, col):
    """Append one column, using bit masks to index exterior coordinates."""
    out = {}
    for mask,a in vec.items():
        for j,b in enumerate(col):
            if not b or mask & (1<<j):
                continue
            sign = -1 if bin(mask>>(j+1)).count("1")%2 else 1
            p = mask | (1<<j)
            out[p] = (out.get(p,0)+sign*a*b)%P
    return {i:x for i,x in out.items() if x}


def tensor(u,v):
    return {(i,j):a*b%P for i,a in u.items() for j,b in v.items()}


def representatives(candidates):
    reduction,keep = {},[]
    for state in candidates:
        u,v,_ = state
        if insert(reduction,tensor(u,v)):
            keep.append(state)
    return keep


def rank_dp(cross,L,R,k):
    # Use exact tensors to reduce each color, then build up to k by extension.
    pairs = []
    for color in (0,1):
        basis = {}
        for i,x,y,c in cross:
            if c==color:
                a,b = wedge({0:1},L[x]),wedge({0:1},R[y])
                if insert(basis,tensor(a,b)):
                    pairs.append((i,x,y,c))
    states = {0:[({0:1},{0:1},())]}
    for _ in range(k):
        new = {}
        for r,family in states.items():
            for u,v,F in family:
                for i,x,y,c in pairs:
                    a,b = wedge(u,L[x]),wedge(v,R[y])
                    if a and b:
                        new.setdefault(r+c,[]).append((a,b,F+(i,)))
        states = {r:representatives(f) for r,f in new.items()}
    return {r:f[0][2] for r,f in states.items() if f}


def layers(N,edges):
    """Enumerate all weights; return (cut, {weight:witness})."""
    cut = best_cut(N,edges)
    if cut is None:
        return None,{}
    s = cut.side
    X = {i for i in range(N) if s[i]}
    Y = {j for j in range(N) if s[N+j]}
    Z = set(range(N))-Y
    T = set(range(N))-X
    inside = [(i,j,t) for t,(i,j,c) in enumerate(edges) if i in X and j in Y]
    outside = [(j,i,t) for t,(i,j,c) in enumerate(edges) if i in T and j in Z]
    cross = [(t,i,j,cut.labels[t]) for t,(i,j,c) in enumerate(edges) if i in X and j in Z]
    L = expose_rep(X,Y,inside,cut.k)
    R = expose_rep(Z,T,outside,cut.k)
    if L is None or R is None:
        return cut,{}
    d = rank_dp(cross,L,R,cut.k)
    ans = {}
    for r,F in d.items():
        a = matching(X-{edges[i][0] for i in F},Y,inside)
        b = matching(Z-{edges[i][1] for i in F},T,outside)
        if a is None or b is None:
            raise ArithmeticError("extension failed")
        M = F+a+b
        if (sorted(edges[i][0] for i in M)!=list(range(N)) or
                sorted(edges[i][1] for i in M)!=list(range(N)) or
                sum(edges[i][2] for i in M)!=r+cut.offset):
            raise ArithmeticError("incorrect witness")
        ans[r+cut.offset] = M
    return cut,ans


def solve(N,edges,target):
    if not 0<=target<=N:
        return Result("NO",reason="range")
    cut,witnesses = layers(N,list(edges))
    if cut is None:
        return Result("NO",reason="infeasible potential flow")
    if target in witnesses:
        return Result("YES",witnesses[target],reason=f"cut rank {cut.k}")
    return Result("NO",reason=f"cut rank {cut.k}")
