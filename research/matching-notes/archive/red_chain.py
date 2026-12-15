"""Section 101. Ordered two-choice cuts from a two-hole matching.

The input graph must be bicritical. All prices and coordinates are in
quarters, and threshold samples are midpoints between consecutive grid
coordinates. No numerical tolerances or randomized choices are used.
"""
if __package__:
    from .augment_dual import dual
    from .general_cut import _components
else:
    from augment_dual import dual
    from general_cut import _components


def _geometry(n,r,Z,x,y):
    """Distances along the x--y spine and off-spine activation radii."""
    V = frozenset(range(n))
    kids = _components(V,Z)
    height = {V:0}
    for B in kids:
        for C in kids[B]:
            height[C] = height[B]+Z.get(C,0)
    assert all(x not in B or y not in B for B in Z)
    start = height[frozenset([x])]
    end = start+height[frozenset([y])]
    # Projection, distance to the axis, and ancestor activation radius.
    attributes = {V:(start,0,0)}
    leaves = {}
    stops = []
    for B in kids:
        a,d,bound = attributes[B]
        for C in kids[B]:
            h = height[C]
            if len(C)>1 and (x in C or y in C):
                attributes[C] = (start-h if x in C else start+h,0,0)
            elif len(C)>1:
                cap = min(height[frozenset([v])]-height[B]-r[v] for v in C)-d
                if cap>bound:
                    stops.append((C,a,bound,cap))
                attributes[C] = (a,d+Z[C],max(bound,cap))
            else:
                v = next(iter(C))
                leaves[v] = (a,d,bound)
    return end,leaves,stops


def chain(n,edges,N):
    """Return (number of retainable marks, list of (left, right, positives)).

    N consists of edge IDs and leaves exactly two vertices free. Marks
    are just its red edges. Left and right are the two inactive shores.
    The middle is their complement. The positive points are in the middle.
    Empty output is possible when the number of marks is small.
    """
    N = tuple(N)
    E = tuple(edges)
    used = [v for i in N for v in E[i][:2]]
    if n<4 or len(used)!=n-2 or len(set(used))!=n-2:
        raise ValueError("expected n>=4 and a matching leaving two vertices")
    V = frozenset(range(n))
    x,y = sorted(V-set(used))
    b = frozenset(v for i in N if E[i][2] for v in E[i][:2])
    marked = {i for i in N if E[i][2]}
    if not marked:
        return 0,[]
    costs = [(u,v,0 if i in marked else int(u in b)+int(v in b))
             for i,(u,v,_) in enumerate(E)]
    Y,Z,W = dual(n,costs,N)
    k = len(marked.intersection(W))
    r = [2*int(v in b)-Y[v] for v in range(n)]
    assert k and sum(r)-sum(Z.values())==4*k
    D,leaves,stops = _geometry(n,r,Z,x,y)
    assert D-r[x]-r[y]==4*(len(marked)-k)
    assert -2*k<=r[x]<=0 and -2*k<=r[y]<=0
    result = []
    last = -4*k
    for s in range(-r[x],D+r[y]):
        if s-last<4*k:
            continue
        t = 2*s+1
        P,A,B = set(),set(),set()
        count = sum(2*lo<=abs(2*a-t)<2*hi for C,a,lo,hi in stops)
        for v,(a,d,bound) in leaves.items():
            distance = abs(2*a-t)
            if distance<2*bound:
                continue
            if distance+2*d<2*r[v]:
                P.add(v)
            elif distance+2*d<-2*r[v]:
                count += 1
            elif 2*a<t:
                A.add(v)
            else:
                B.add(v)
        assert len(P)>=count+2 and x in A and y in B
        if len(P)!=count+2:
            continue
        assert len(A)%2==len(B)%2==0
        if result:
            U,T,_ = result[-1]
            assert U<A and B<T and len(V-T-A)<=1
        result.append((frozenset(A),frozenset(B),frozenset(P)))
        last = s
    assert (len(result)+3)*k>=len(marked)
    return k,result


def slabs(n,cuts):
    """List adjacent nested choices. An arc is (old, new, induced set)."""
    V = frozenset(range(n))
    before = (frozenset(),)
    for after in [(A,V-B) for A,B,P in cuts]+[(V,)]:
        yield tuple((S,T,T-S) for S in before for T in after if S<=T)
        before = after


def spectrum(n,cuts,query,within=None):
    """Intersect all pieces with within, whose complement must have a PM."""
    V = frozenset(range(n)) if within is None else frozenset(within)
    prev = {frozenset():{0:()}}
    for arcs in slabs(n,cuts):
        nxt = {}
        for S,T,U in arcs:
            if not prev.get(S):
                continue
            local = query(U & V)
            dest = nxt.setdefault(T,{})
            for a,I in prev[S].items():
                for b,J in local.items():
                    dest.setdefault(a+b,I+tuple(J))
        prev = nxt
    return prev.get(frozenset(range(n)),{})
