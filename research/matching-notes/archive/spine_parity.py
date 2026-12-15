"""Minimum cost of each binary label with a supplied path cover.

Vertices are 0..n-1 in order along the concatenation of the paths. A spine is
a list of n-1 entries for consecutive vertex pairs: the ID of the input edge
or None for a break. Rows are (u, v, integer_cost, binary_label).
"""
from itertools import combinations


def validate(n, E, spine):
    if type(n) is not int or n < 0 or len(spine)!=max(n-1,0):
        raise ValueError("one entry per consecutive pair")
    for u,v,w,p in E:
        if not (all(type(x) is int for x in (u,v,w,p))
                and 0<=u<n and 0<=v<n and u!=v and p in (0,1)):
            raise ValueError("bad vertex, weight or label")
    for i,k in enumerate(spine):
        if k is not None and (type(k) is not int or not 0<=k<len(E)
                              or set(E[k][:2])!={i,i+1}):
            raise ValueError("spine entry does not join consecutive vertices")


def potential2(n, E, spine, cover=()):
    """Twice a potential allowing negative chords incident to cover only."""
    equality=set(spine)
    cover=set(cover)
    arcs=[]
    for k,(u,v,w,_) in enumerate(E):
        if k not in equality and (u in cover or v in cover):continue
        arcs.extend([(2*v+1,2*u,w),(2*u+1,2*v,w)])
        if k in equality:
            arcs.extend([(2*u,2*v+1,-w),(2*v,2*u+1,-w)])
    d=[0]*(2*n)
    for _ in range(2*n):
        changed=False
        for u,v,w in arcs:
            if d[v]>d[u]+w:
                d[v]=d[u]+w
                changed=True
        if not changed:break
    else:
        if n:return None
    z=[d[2*i]-d[2*i+1] for i in range(n)]
    for k,(u,v,w,_) in enumerate(E):
        if k not in equality and (u in cover or v in cover):continue
        assert z[u]+z[v]<=2*w
        if k in equality:assert z[u]+z[v]==2*w
    return z


def guaranteed_cap(n, E, spine):
    """Find a sufficient number of intervals, allowing negative chords."""
    if not n:return 0
    c=1+spine.count(None)
    if c+6 >= (n+1)//2:return (n+1)//2
    if potential2(n,E,spine) is not None:return c+6
    # Alternating shifts on each path preserve its zero reduced costs.
    z=[0]*n
    path=[0]*n
    for i,k in enumerate(spine):
        path[i+1]=path[i]+int(k is None)
        if k is not None:z[i+1]=2*E[k][2]-z[i]
    forced=set()
    used=set()
    left_edges=0
    for u,v,w,_ in E:
        if z[u]+z[v]>2*w:
            left_edges+=1
            if path[u]==path[v] and (u-v)%2 and not (u in forced or v in forced):
                forced.update([u,v])
            if u not in used and v not in used:used.update([u,v])
    b=min(left_edges,len(used),n//2)
    # If an unknown potential has negative matching number m, the two
    # endpoints of every edge of a maximal negative matching cover all
    # its negative chords. Stop early if this cannot shrink the table.
    for k in range(max(1,len(forced)//2),b):
        if 2*k+c+6 >= (n+1)//2:break
        if any(potential2(n,E,spine,S) is not None
               for S in combinations(range(n),k)):
            b=k
            break
    return min((n+1)//2,2*(b+2)+c+2)


def intervals(n, limit):
    """All nonempty even vertex sets having at most limit runs of ones."""
    for k in range(1,min(limit,(n+1)//2)+1):
        for t in combinations(range(n+1),2*k):
            if sum(t)&1:continue
            m=0
            for i in range(0,2*k,2):
                m|=(1<<t[i+1])-(1<<t[i])
            yield m


def solve(n, edges, spine, *, promised_bound=None):
    """Return parity -> (minimum cost, tuple of edge IDs).

    By default find a safe cap. An explicitly supplied bound must apply to
    a cost-then-chord-minimal witness of each feasible parity under some
    path-zeroing potential. This mathematical promise is not verified.
    """
    E=tuple(edges)
    spine=tuple(spine)
    validate(n,E,spine)
    if promised_bound is not None and (type(promised_bound) is not int or promised_bound<0):
        raise ValueError("expected a nonnegative integer promise")
    if n%2:return {}
    if n==0:return {0:(0,())}
    if promised_bound is None:limit=guaranteed_cap(n,E,spine)
    else:limit=min(n//2,2*promised_bound+spine.count(None)+7)
    # Sparse forward version of the union recurrence.
    layers=[{} for _ in range(n//2+1)]
    def insert(level,m,p,w,x):
        table=layers[level].setdefault(m,{})
        if p not in table or w<table[p][0]:table[p]=(w,x)
    for k,(u,v,w,p) in enumerate(E):
        insert(1,(1<<u)|(1<<v),p,w,(k,))
    for s in range(2,n//2+1):
        for i in range(1,s//2+1):
            j=s-i
            for u,L in layers[i].items():
                for v,R in layers[j].items():
                    if (i==j and u>=v) or u&v:continue
                    m=u|v
                    if bin(m&~(m<<1)).count("1")>limit:continue
                    for a,(w,x) in L.items():
                        for b,(r,y) in R.items():
                            insert(s,m,a^b,w+r,x+y)
    return layers[-1].get((1<<n)-1,{})
