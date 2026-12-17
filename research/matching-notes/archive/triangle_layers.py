"""Section 95: all triangle constraints, selector splitting, and odd layers.

The small LP reference backend uses exact Bland simplex. For the bit bound
in the theorem use polynomial-time rational LP instead of the simplex.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations
if __package__:
    from .unweighted import maximum
    from .odd_layers import solve as layers
else:
    from unweighted import maximum
    from odd_layers import solve as layers


def _simplex(n,E,tri,R):
    """Solve the dual subject to y >= -R via a primal slack tableau."""
    m = len(E)
    size = n+len(tri)
    basis = list(range(m,m+size))
    D = []
    for i in range(size):
        if i<n:
            row = [int(u==i or v==i) for u,v,c in E]
        else:
            S = tri[i-n]
            row = [int(u in S and v in S) for u,v,c in E]
        D.append(list(map(Fraction,row+[int(i==j) for j in range(size)]+[1])))
    D.append(list(map(Fraction,[-2*c-2*R for _,_,c in E]+[0]*(size+1))))
    while True:
        j = next((j for j,v in enumerate(D[-1][:-1]) if v<0),None)
        if j is None:
            break
        _,_,i = min((row[-1]/row[j],basis[i],i) for i,row in enumerate(D[:-1])
                    if row[j]>0)
        basis[i] = j
        a = D[i][j]
        D[i] = [v/a for v in D[i]]
        for t,row in enumerate(D):
            if t!=i and row[j]:
                f = row[j]
                D[t] = [x-f*y for x,y in zip(row,D[i])]
    vals = D[-1][m:-1]
    x = [Fraction(0)]*m
    for i,j in enumerate(basis):
        if j<m:
            x[j] = D[i][-1]
    return [v-R for v in vals[:n]],{S:z for S,z in zip(tri,vals[n:]) if z},x


def triangle_dual(n,edges):
    """Given existence of a PM, return optimal prices in doubled units."""
    E = [(u,v,c) for u,v,c in edges if u!=v]
    pairs = {frozenset((u,v)) for u,v,c in E}
    tris = [T for T in combinations(range(n),3)
            if all(frozenset(e) in pairs for e in combinations(T,2))]
    R = 8*(n+1)*(1+max((c for _,_,c in E),default=0))
    y,z,x = _simplex(n,E,tris,R)
    # Strict margin is available for the lower coordinate bounds, hence
    # primal vertex degrees equal one, even with degeneracy.
    assert all(sum(a for (u,v,c),a in zip(E,x) if j in (u,v))==1 for j in range(n))
    value = sum(2*c*a for (u,v,c),a in zip(E,x))
    for A,B in combinations(list(z),2):
        common = set(A).intersection(B)
        if len(common)==2:
            s = min(z[A],z[B])
            for u in common:
                y[u] += s
            z[A] -= s
            z[B] -= s
    keep = [A for A in z if z[A]]
    if any(a.denominator!=1 for a in y+list(z.values())):
        y,z,_ = _simplex(n,E,keep,R)
    assert all(a.denominator==1 for a in y+list(z.values()))
    y = tuple(map(int,y))
    z = {A:int(v) for A,v in z.items() if v}
    assert sum(y)+sum(z.values())==value
    assert all(y[u]+y[v]+sum(v0 for T,v0 in z.items() if u in T and v in T)>=2*c
               for u,v,c in E)
    return y,z


def split(n,E,y,z):
    """Copies for all positive triangles, plus a copy for the other edges."""
    index = {}
    h = list(y)
    aux = []
    cells = []
    for T,q in z.items():
        group = []
        for v in T:
            index[v,T] = len(h)
            group.append(len(h))
            h.append(y[v])
        cells.append((tuple(group),q))
    for v in range(n):
        copies = [v]+[index[v,T] for T in z if v in T]
        for _ in copies[1:]:
            j = len(h)
            h.append(-y[v])
            aux.extend((i,j,0,None) for i in copies)
    X = []
    for e,(u,v,c) in enumerate(E):
        if u==v:
            continue
        candidate = [T for T in z if u in T and v in T]
        assert len(candidate)<=1
        if candidate:
            T = candidate[0]
            u,v = index[u,T],index[v,T]
        X.append((u,v,2*c,e))
    return h,cells,X+aux


def choices(m,budget):
    """For any <= budget positions, represent every two-coloring."""
    if not m or budget<=0:
        yield frozenset()
        return
    bound = 4*budget**2*(m+1).bit_length()+4
    if m<=bound:
        for j in range(min(m,budget)+1):
            for A in combinations(range(m),j):
                yield frozenset(A)
        return
    seen = set()
    for mod in range(1,bound+1):
        for j in range(min(mod,budget)+1):
            for A in combinations(range(mod),j):
                selected = frozenset(i for i in range(m) if i%mod in A)
                if selected not in seen:
                    seen.add(selected)
                    yield selected


def transform(h,groups,X,contract):
    """Return n, edges, cells and expansion labels for one branch."""
    k = len(h)
    who = {v:j for j,(T,q) in enumerate(groups) for v in T}
    local = [[] for _ in groups]
    outer = []
    for u,v,c,e in X:
        if u in who and who[u]==who.get(v):
            local[who[u]].append((u,v,c,e))
        else:
            outer.append((u,v,c,e))
    owner = {}
    menus = {}
    cells = []
    size = 0
    for v in range(k):
        if v not in who:
            owner[v] = size
            cells.append((h[v],(size,)))
            size += 1
            menus[v] = [(0,())]
    for j,(T,q) in enumerate(groups):
        if j in contract:
            price = q+sum(h[u] for u in T)
            cells.append((price,(size,)))
            for v in T:
                owner[v] = size
                menus[v] = [(c,(e,)) for u,w,c,e in local[j] if v not in (u,w)]
            size += 1
        else:
            # Drop all positive internal edges. Cover the free edges
            # with the old prices plus at most q, or use a single odd cell.
            blue = {frozenset((u,v)) for u,v,c,e in local[j] if not c}
            for v in T:
                owner[v] = size
                size += 1
                menus[v] = [(0,())]
            if len(blue)==3 and max(h[v] for v in T)<0:
                cells.append((max(h[v] for v in T),tuple(owner[v] for v in T)))
            else:
                H = {v:h[v] for v in T}
                if not blue:
                    pass
                elif len(blue)<3:
                    center = min(set(T).intersection(*blue))
                    H[center] += q
                elif sum(h[v]<0 for v in T)==1:
                    v = next(v for v in T if h[v]<0)
                    H[v] += q
                else:
                    H = {v:max(0,h[v]) for v in T}
                cells.extend((H[v],(owner[v],)) for v in T)
            outer.extend(a for a in local[j] if not a[2])
    E,labels = [],[]
    for u,v,c,e in outer:
        for a,A in menus[u]:
            for b,B in menus[v]:
                E.append((owner[u],owner[v],c+a+b))
                labels.append(A+B+(() if e is None else (e,)))
    return size,E,cells,labels


def solve(n,edges,stats=None,dual=None):
    if stats is None:
        stats = Counter()
    E = tuple(edges)
    if any(not isinstance(c,int) or c<0 for u,v,c in E):
        raise ValueError("expected nonnegative integer costs")
    if n%2 or 2*len(maximum(n,E))<n:
        return {}
    y,z = triangle_dual(n,E) if dual is None else dual
    K = sum(y)+sum(z.values())
    stats['budget'] = K
    stats['triangles'] = len(z)
    stats['shared'] = sum(1 for v in range(n) if sum(v in T for T in z)>1)
    h,groups,X = split(n,E,y,z)
    assert sum(h)+sum(q for T,q in groups)==K
    out = {}
    for A in choices(len(groups),K):
        p,F,cells,labels = transform(h,groups,X,A)
        assert sum(r for r,V in cells)<=K
        stats['branches'] += 1
        for w,ids in layers(p,F,cells).items():
            assert not w%2
            M = tuple(i for j in ids for i in labels[j])
            assert sorted(x for i in M for x in E[i][:2])==list(range(n))
            assert sum(2*E[i][2] for i in M)==w
            out[w//2] = M
    return out
