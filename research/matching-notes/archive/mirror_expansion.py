"""Sections 63-65. Undirected exact matching, including nonbipartite graphs.

All returned decisions are exact. The polynomial bound for all targets uses
the hypotheses of Section 65, including two monochromatic perfect matchings.
Vertices 0..n-1, edges (u,v,red_bit), solution a tuple of input edge IDs.
Run with this directory on the Python module search path.
"""
from expansion import _pack, _supply_cut, cost
from exterior_red import _crossing, find
from mirror_residue import sparse
from mirror_short import short
from near_cliques import bounded
from unweighted import maximum


def _mate(n,E,M):
    partner = list(range(n))
    owner = [-1]*n
    for e in M:
        u,v,_ = E[e]
        assert owner[u]==owner[v]==-1 and u!=v
        partner[u],partner[v] = v,u
        owner[u] = owner[v] = e
    return partner,owner


def _adj(n,E):
    adj = [[] for _ in range(n)]
    for e,(u,v,w) in enumerate(E):
        if u!=v:
            adj[u].append((v,e))
            adj[v].append((u,e))
    return adj


def _fill(n,E,A,R):
    """Augment by simple paths of length <=2R+1. Failure is inconclusive."""
    adj = _adj(n,E)
    M = set(A)
    while 2*len(M)<n:
        mate,owner = _mate(n,E,M)
        stack = [(u,(),{u}) for u in range(n) if owner[u]<0]
        found = None
        while stack and found is None:
            u,path,used = stack.pop()
            for v,e in adj[u]:
                if v in used:
                    continue
                if owner[v]<0:
                    found = path+(e,)
                    break
                if len(path)<2*R and mate[v] not in used:
                    stack.append((mate[v],path+(e,owner[v]),used|{v,mate[v]}))
        if found is None:
            return None
        M.symmetric_difference_update(found)
    return tuple(sorted(M))


def _chain(n,E,X,Y,R):
    """Round each prefix of each symmetric-difference cycle."""
    X,Y = set(X),set(Y)
    M = set(X)
    xm,xe = _mate(n,E,X)
    ym,ye = _mate(n,E,Y)
    yield tuple(sorted(M))
    for edge in sorted(X-Y):
        if edge not in M:
            continue
        start = u = E[edge][0]
        M.remove(edge)
        while True:
            v = ym[u]
            if v==xm[start]:
                M.add(ye[u])
                yield tuple(sorted(M))
                break
            M.remove(xe[v])
            M.add(ye[u])
            rounded = _fill(n,E,M,R)
            if rounded is None:
                return
            yield rounded
            u = xm[v]
    assert M==Y


def prune(n,E,X,F,a):
    """Mirror-closed pruning. F is a union of pairs of X."""
    mate,_ = _mate(n,E,X)
    arcs = [(i,mate[j]) for x,y,_ in E if x!=y for i,j in ((x,y),(y,x))]
    U = set(range(n))-set(F)
    assert all(mate[u] in U for u in U)
    while U:
        S = _supply_cut(n,arcs,U,a)
        if not S:
            break
        U -= S|{mate[x] for x in S}
    return U


def _points(E,M):
    return {u for e in M for u in E[e][:2]}


def reserve(n,E,X,F,R):
    """Use one admissible simple cycle at a time. X is all blue."""
    mate,owner = _mate(n,E,X)
    adj = _adj(n,E)
    free = set(range(n))-set(F)
    used = [0]*(R+1)
    generated = {0}
    def search():
        for s in sorted(free):
            stack = [(s,(),{s,mate[s]},0)]
            while stack:
                u,path,seen,h = stack.pop()
                for v,e in adj[u]:
                    if e==owner[u] or v not in free:
                        continue
                    w = h+E[e][2]
                    if v==mate[s] and w not in generated:
                        return w,path+(e,)
                    if v not in seen and len(path)+1<R:
                        stack.append((mate[v],path+(e,),seen|{v,mate[v]},w))
        return None
    items = []
    while free and R:
        got = search()
        if got is None:
            break
        h,C = got
        assert 1<=h<=len(C)<=R
        items.append(got)
        free -= _points(E,C)
        used[h] += 1
        if used[h]==R:
            for j in range(h,R+1):
                if j-h in generated:
                    generated.add(j)
    return items


def _combine(n,E,X,Y,Z,items,r,R,a,stats):
    """Freeze Z's changed pairs, use X outside the core and selected cycles."""
    S = set(X)-set(Z)
    F = _points(E,S)|_points(E,(e for h,C in items for e in C))
    table = _pack(items)
    gap = r-cost(E,Z)
    def emit(base,C):
        changed = _points(E,C)
        return tuple(sorted(tuple(e for e in base if E[e][0] not in changed)+C))
    if gap in table:
        stats['method'] = 'reserve'
        return emit(Z,table[gap])
    U = prune(n,E,X,F,a)
    stats['pruned'] += n-len(F)-len(U)
    if not U:
        return None
    label = {u:i for i,u in enumerate(sorted(U))}
    H,ids,rev = [],[],{}
    for e,(x,y,w) in enumerate(E):
        if x in U and y in U:
            rev[e] = len(H)
            ids.append(e)
            H.append((label[x],label[y],w))
    A = tuple(rev[e] for e in X if e in rev)
    B = _fill(len(U),H,[rev[e] for e in Y if e in rev],R)
    if B is None:
        return None
    fixed = tuple(e for e in Z if e not in rev)
    def complete(M):
        delta = gap-cost(H,M)
        if delta in table:
            return emit(fixed+tuple(ids[e] for e in M),table[delta])
        return None
    chain = list(_chain(len(U),H,A,B,R))
    for M in chain:
        found = complete(M)
        if found is not None:
            stats['method'] = 'bridge'
            return found
    for M in chain:
        delta = gap-cost(H,M)
        if any(abs(t-delta)<=R for t in table):
            for N in short(len(U),H,M,len(U)//2+1,R).values():
                found = complete(N)
                if found is not None:
                    stats['method'] = 'corrected'
                    return found
    return None


def _mono(n,E):
    ids = [e for e,(x,y,w) in enumerate(E) if not w]
    T = maximum(n,[E[e] for e in ids])
    return tuple(ids[e] for e in T) if 2*len(T)==n else None


def _order(n,E):
    adj = _adj(n,[(u,v,w) for u,v,w in E if not w])
    seen,order = set(),[]
    for u in range(n):
        stack = [u]
        while stack:
            x = stack.pop()
            if x not in seen:
                seen.add(x)
                order.append(x)
                stack.extend(y for y,_ in adj[x] if y not in seen)
    pos = {x:i for i,x in enumerate(order)}
    pairs = [sorted((pos[u],pos[v])) for u,v,w in E if u!=v and not w]
    return order,len(_crossing(pairs)[1])


def solve(n,edges,r,stats=None):
    if not isinstance(n,int) or n<0 or not isinstance(r,int):
        raise ValueError("invalid size or target")
    E = tuple(edges)
    if any(not (isinstance(x,int) and isinstance(y,int) and
                0<=x<n and 0<=y<n and w in (0,1)) for x,y,w in E):
        raise ValueError("invalid 0/1 graph")
    if stats is None:
        stats = {}
    stats.update(method='range',stage=0,radius=0,pruned=0)
    k = n//2
    if n%2 or not 0<=r<=k:
        return None
    def finish(M,method):
        stats['method'] = method
        if M is not None:
            assert sorted(x for e in M for x in E[e][:2])==list(range(n))
            assert cost(E,M)==r
            return tuple(sorted(M))
        return None
    inv = tuple((u,v,1-w) for u,v,w in E)
    X,Y = _mono(n,E),_mono(n,inv)
    if r in (0,k):
        return finish(X if r==0 else Y,'extreme')
    base = X if X is not None else (Y if Y is not None else maximum(n,E))
    if len(base)<k:
        return finish(None,'infeasible')
    degree = max(map(len,_adj(n,E)),default=0)
    sides = [(H,A,B,t,*_order(n,H)) for H,A,B,t in
             ((E,X,Y,r),(inv,Y,X,k-r))]
    sides.sort(key=lambda x:x[3])
    for s in range(1,k+1):
        R = min(k,s*(n+2).bit_length())
        stats.update(stage=s,radius=R)
        for q in range(2,s+2):
            table = sparse(n,E,q,s)
            if table is not None and r%q not in table:
                return finish(None,'congruence')
        if X is not None and Y is not None and degree<=s+2:
            for H,A,B,t,order,rho in sides:
                for q in range(1,s+1):
                    Z = A if q==1 else short(n,H,A,q,R).get(t%q)
                    if Z is None:
                        continue
                    items = reserve(n,H,A,_points(H,set(A)-set(Z)),R)
                    for a in range(1,s+1):
                        ans = _combine(n,H,A,B,Z,items,t,R,a,stats)
                        if ans is not None:
                            return finish(ans,stats['method'])
        for H,A,B,t,order,rho in sides:
            if max(t,rho)<=R:
                return finish(find(n,H,t,order),'endpoint')
        if R==k:
            return finish(bounded(n,E,base,r,k),'full')
    raise AssertionError("unreachable")
