"""Section 45. Exact bipartite matching parameterized by normalized span.

spectrum(n,edges) returns {attainable integer: tuple of original edge IDs}.
Rows and columns are each 0..n-1. Parallel edges and signed costs are allowed.
Time is exponential in the parameter and polynomial in the input for fixed K.
"""
from itertools import combinations,product
from math import gcd
from functools import lru_cache

from mod_four import _blocks,_validate
from rank_cut import distances,matching
from threshold_lattice import _optimal


def normalize(n,E):
    """Return a minimum matching, offset, gcd, reduced costs and upper dual."""
    _validate(n,E)
    A = _optimal(n,E)
    if A is None:
        return None
    low = sum(E[e][2] for e in A)
    owner = {E[e][1]:i for i,e in enumerate(A)}
    arcs = [(i,owner[j],w-E[A[i]][2]) for i,j,w in E]
    blocks = _blocks(n,arcs,set(),1)
    group = {i:t for t,B in enumerate(blocks) for i in B}
    keep = [e for e,(i,j,w) in enumerate(arcs) if group[i]==group[j]]
    adj = [[] for _ in range(n)]
    for e in keep:
        u,v,w = arcs[e]
        adj[u].append((v,w))
    phi = {}
    for B in blocks:
        u = min(B)
        phi[u] = 0
        queue = [u]
        for i in queue:
            for j,w in adj[i]:
                if j not in phi:
                    phi[j] = phi[i]+w
                    queue.append(j)
    c = {e:w+phi[i]-phi[j] for e in keep for i,j,w in (arcs[e],)}
    g = gcd(*c.values()) if c else 0
    if not g:
        return A,low,0,{},[],[]
    D,_ = distances(n,[(arcs[e][0],arcs[e][1],c[e]//g,1) for e in keep])
    c = {e:c[e]//g + D[arcs[e][0]] - D[arcs[e][1]] for e in keep}
    assert min(c.values())>=0
    B = _optimal(n,[(E[e][0],E[e][1],-c[e]) for e in keep])
    B = [keep[e] for e in B]
    q,_ = distances(n,[(E[B[i]][1],j,c[B[i]]-c[e],1)
                        for e in keep for i,j,_ in (E[e],)])
    p = [q[E[B[i]][1]]+c[B[i]] for i in range(n)]
    h = {}
    for i,v in enumerate(p):
        h[group[i]]=min(h.get(group[i],v),v,q[E[A[i]][1]])
    p = [p[i]-h[group[i]] for i in range(n)]
    q = [q[j]-h[group[owner[j]]] for j in range(n)]
    assert all(p[E[e][0]]-q[E[e][1]]>=c[e] for e in keep)
    assert sum(p)-sum(q)==sum(c[e] for e in B)
    return A,low,g,c,p,q


def _colorings(V,d):
    """All colorings made by at most d^2 leaves testing one index bit."""
    l = max(1,(max(V,default=0)).bit_length())
    def visit(U,budget):
        for j in range(d):
            yield {x:j for x in U}
        for bit in range(l) if budget>1 else ():
            A = frozenset(x for x in U if (x>>bit)&1)
            B = U-A
            if not A or not B:
                continue
            # Every child has at most as many nonempty leaves as vertices.
            for k in range(1,min(len(A),budget-1)+1):
                for a in visit(A,k):
                    for b in visit(B,min(len(B),budget-k)):
                        yield {**a,**b}
    yield from visit(V,min(d*d,len(V)))


def _anchor_boxes(L,R,inside,M,d):
    """Section 43 on the network of alternating paths from exposed rows."""
    end = {e:u for u,v,e in inside}
    start = {e:v for u,v,e in inside}
    mate = {start[e]:end[e] for e in M}
    src = L-set(mate.values())
    adj = {u:set() for u in L}
    for u,v,e in inside:
        adj[u].add(mate[v])
    reach = set(src)
    queue = list(reach)
    for u in queue:
        for v in adj[u]-reach:
            queue.append(v)
            reach.add(v)
    V = frozenset(reach)
    pred = {u:frozenset(x for x in V if u in adj[x]) for u in V}
    # The maximum number of rows of S exposed by an internal matching
    # is |S|-|R|+nu(L-S,R). Compute it by a zero/one assignment with
    # d dummy columns. The original columns must all be matched.
    rows = {u:i for i,u in enumerate(sorted(L))}
    cols = {v:i for i,v in enumerate(sorted(R))}
    fixed = [(rows[u],cols[v],0) for u,v,e in inside]

    @lru_cache(None)
    def rank(S):
        E = fixed+[(i,j,-int(u in S)) for u,i in rows.items()
                   for j in range(len(R),len(L))]
        T = _optimal(len(L),E)
        return -sum(E[e][2] for e in T)

    @lru_cache(None)
    def plans(S):
        r = rank(S)
        if r==d:
            return (frozenset(),)
        F = frozenset(v for v in V if rank(S|{v})==r)
        choices = set()
        for u in F:
            if u in src:
                choices.add(frozenset([u]))
            elif pred[u]-F:
                for T in plans(F|pred[u]):
                    choices.add(T|{u})
        return tuple(choices)
    anchors = {v:plans(frozenset([v])) for v in V}
    for C in _colorings(V,d):
        parts = [set() for _ in range(d)]
        for v in V:
            if any(all(C[x]==C[v] for x in T) for T in anchors[v]):
                parts[C[v]].add(v)
        if all(parts):
            yield parts


def _boxes(L,R,inside,M,d):
    if d==0:
        yield []
        return
    if d<=2:
        # A rank-two matroid on the nonloops is a partition into
        # parallel classes. Separate any two classes by one binary bit.
        possible = sorted(x for x in L if matching(L-{x},R,inside) is not None)
        if d==1:
            yield [set(possible)]
            return
        classes = []
        labels = {}
        for x in possible:
            j = next((i for i,y in enumerate(classes)
                      if matching(L-{x,y},R,inside) is None),len(classes))
            if j==len(classes):
                classes.append(x)
            labels[x]=j
        for b in range((len(classes)-1).bit_length()):
            yield [{x for x in possible if (labels[x]>>b)&1==t} for t in (0,1)]
        return
    # Bounded by 2^{O(d^2 log(d+1))}. Ordering is free because all
    # bit strings of fees are tried below.
    if len(L)<=(d+1)**d:
        for T in combinations(sorted(L),d):
            if matching(L-set(T),R,inside) is not None:
                yield [{x} for x in T]
        return
    yield from _anchor_boxes(L,R,inside,M,d)


def _expand(E,steps):
    chosen = set()
    for L,R,inside,ported in reversed(steps):
        used = [u for e,u in ported.items() if e in chosen]
        assert len(used)==len(set(used))==len(L)-len(R)
        M = matching(L-set(used),R,inside)
        assert M is not None
        chosen.update(M)
    return tuple(sorted(chosen,key=lambda e:E[e][0]))


def spectrum(n,edges):
    E = tuple(edges)
    prep = normalize(n,E)
    if prep is None:
        return {}
    A,low,g,c,p,q = prep
    if not g:
        return {low:tuple(A)}
    K = sum(p)-sum(q)
    result = {}
    # (height, indices of old virtual rows, unclosed edges -> row,
    #  fee so far, steps for reconstruction)
    todo = [(max(p),0,{},0,())]
    byrow = [[] for i in p]
    for e in c:
        byrow[E[e][0]].append(e)
    while todo:
        a,old,open_edges,value,steps = todo.pop()
        L = set(range(n,n+old))
        R = {v for v,y in enumerate(q) if y==a}
        pending = dict(open_edges)
        for u,x in enumerate(p):
            if x==a:
                L.add(u)
                for e in byrow[u]:
                    pending[e]=u
        inside = [(i,E[e][1],e) for e,i in pending.items() if E[e][1] in R]
        out = {e:i for e,i in pending.items() if E[e][1] not in R}
        d = len(L)-len(R)
        M = matching(L,R,inside)
        if M is None:
            continue
        step = steps+((L,R,inside,out),)
        if a==0:
            assert not d and not out
            w = low+value*g
            if w not in result:
                W = _expand(E,step)
                assert len(W)==n and len({E[e][1] for e in W})==n
                assert sum(E[e][2] for e in W)==w
                result[w]=W
            if len(result)==K+1:
                break
            continue
        for blocks in _boxes(L,R,inside,M,d):
            index = {v:j for j,B in enumerate(blocks) for v in B}
            for h in product((0,1),repeat=d):
                nxt = {e:n+index[i] for e,i in out.items()
                       if i in index and h[index[i]]==int(p[E[e][0]]-a<c[e])}
                if len(set(nxt.values()))==d:
                    todo.append((a-1,d,nxt,value+sum(h),step))
    return result
