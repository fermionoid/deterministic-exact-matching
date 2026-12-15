"""Exact matching with a perfect 1-factorization. See three_tours.md.
D is blue, F and G are the two red factors. Vertices and edge IDs start at 0.
"""
from dataclasses import dataclass
from operator import index
from itertools import chain
from double_word import _parts
from odd_permutation import reduce_graph, edge

def links(a, b):
    assert a != b
    return (a,b) if a<b else (b,a)

def adj(m,edges,partial=False):
    nxt=[-1]*m
    for a,b in edges:
        assert a!=b and nxt[a]==nxt[b]==-1
        nxt[a]=b
        nxt[b]=a
    assert partial or -1 not in nxt
    return nxt

def paths_after(a,b,tips):
    """Pair the tips of a-paths broken by the partial matching b."""
    P={}
    seen=0
    for x in tips:
        assert b[x]==-1
        if x in P:continue
        y=a[x]
        seen+=2
        while b[y]>=0:
            y=a[b[y]]
            seen+=2
            assert seen<=len(a)
        assert y not in P
        P[x],P[y]=y,x
    assert seen==len(a)
    return P

def finish(P,Q,bound,side=None):
    """Join both pairings into tours. All core tips must go to non-core tips."""
    c=[set(),set()]
    for x in P:
        if x>=bound:c[side[x] if side else 0].add(x)
    def add(x):
        pool=c[1-side[x] if side else 0]
        y=next(v for v in pool if v!=x and (len(P)==2 or (v!=P[x] and v!=Q[x])))
        for T in (P,Q):
            a,b=T.pop(x),T.pop(y)
            if a!=y:
                T[a],T[b]=b,a
            else:
                assert not T
        pool.remove(y)
        if x>=bound:c[side[x] if side else 0].remove(x)
        return links(x,y)
    out=[]
    for x in sorted(k for k in P if k<bound):out.append(add(x))
    while P:out.append(add(next(iter(c[0]))))
    return out

def three_check(D,F,G):
    m=2*len(D)
    assert len(D)==len(F)==len(G) and m%4==2
    assert len({links(x,y) for x,y in chain(D,F,G)})==3*(m//2)
    a,b,c=(adj(m,T) for T in (D,F,G))
    for X,Y in ((a,b),(b,c),(c,a)):
        v=0
        for j in range(1,m//2+1):
            v=X[Y[v]]
            assert (j==m//2)==(v==0)
    return True

@dataclass
class Tours:
    D:tuple
    F:tuple
    G:tuple
    L:int
    bound:int
    covered:int
    base:object
    ids:tuple
    pad:bool
    trivial:bool
    side:object
    @property
    def n(self):return 2*len(self.D)
    @property
    def target(self):return self.base.t
    def lift(self,matching):
        """Blue edges left out, in D's ordering."""
        row=tuple(map(index,matching))
        if self.trivial:
            if row or self.base.target:raise ValueError('no such input matching')
            I=[0]
        else:
            lookup={v:i for i,v in enumerate(self.ids)}
            if any(i not in lookup for i in row):raise ValueError('bad input edge ID')
            I=[lookup[i] for i in row]
            if self.pad:I.append(len(self.ids))
        return self.base.lift_core(I)
    def red_edges(self,deleted):
        U=frozenset(map(index,deleted))
        if any(x<0 or x>=len(self.D) for x in U):raise ValueError('bad D index')
        if len(U)==len(self.D):raise ValueError('all blue pairs cannot be omitted here')
        active={v for i in U for v in self.D[i]}
        a,b=(adj(self.n,Z) for Z in (self.F,self.G))
        x=next(v for v in range(self.n) if v not in active)
        v=x
        out=[]
        last=None
        for j in range(self.n):
            v=(a if not j%2 else b)[v]
            if v in active:
                if last is None:last=v
                else:
                    out.append(links(last,v))
                    last=None
            elif last is not None:raise ValueError('odd red run')
        assert v==x and len(out)==len(U)
        return frozenset(out)
    def project(self,deleted):
        U=frozenset(deleted)
        if len(U)!=self.target:raise ValueError('wrong target')
        H=self.red_edges(U)
        take=self.base.matching(i for i,(x,y) in enumerate(self.base.ports)
                                  if links(2*x,2*y) in H)
        if self.trivial:return ()
        return tuple(self.ids[j] for j in take if j<len(self.ids))

def build(n,edges,r):
    n,r=index(n),index(r)
    pre=reduce_graph(n,edges,r)
    C=_parts(pre.instance.n,pre.instance.edges)
    if C==():
        pre=reduce_graph(1,(),0)
        C=(0,1)
    n=pre.instance.n
    E=pre.instance.edges
    pad=len(E)%2==0
    if pad:
        E=E+((n,n+1,0),)
        if C is not None:C=C+(0,1)
        n+=2
    A=reduce_graph(n,E,pre.instance.target).instance
    N=n//2
    w=2*A.q+1
    m=n*w
    k=m+N
    p=k-len(E)
    T=(w+3)*N
    L=4*T+7
    size=2*(k+L*p)
    # D remains indexed by its physical core letter on the first m entries.
    D=[(2*i,2*i+1) for i in range(m)]
    F=[links(2*i,2*j) for i,j in A.ports]
    G=[(2*i+1,2*i+2) for i in range(m) if i%w<w-1]
    G+=[(2*w*u,2*m+u) for u in range(n)]
    if C is not None:
        pair=zip((i for i in range(n) if not C[i]),(i for i in range(n) if C[i]))
        side=[C[i//w]^(j%2) for i in range(m) for j in range(2)]+[1-t for t in C]
    else:
        pair=zip(range(0,n,2),range(1,n,2))
        side=None
    G+=[links(2*w*(u+1)-1,2*w*(v+1)-1) for u,v in pair]
    a=adj(2*k,G)
    X=set(v for f in F for v in f)
    rows=[(a[u],u,v,a[v]) for u,v in F]
    rows.extend((u,v) for u,v in G if u not in X and v not in X)
    assert len(rows)==p
    if side:
        rows=[t if side[t[0]]==0 else t[::-1] for t in rows]
    for j in range(p):
        t=2*(k+j*L)
        if side:side.extend([0,1]*L)
        G.extend((t+2*i,t+2*i+1) for i in range(L))
        F.append(links(rows[j-1][-1],t))
        F.extend((t+2*i+1,t+2*i+2) for i in range(L-1))
        F.append(links(t+2*L-1,rows[j][0]))
        D.extend((t+2*i,t+2*((i+1)%L)+1) for i in range(L) if i!=2*T+2)
    a=adj(size,D,True)
    tips=[i for i,v in enumerate(a) if v<0]
    P,Q=(paths_after(adj(size,X),a,tips) for X in (F,G))
    D.extend(finish(P,Q,2*k,side))
    if side:
        assert all(side[x]!=side[y] for x,y in chain(D,F,G))
    assert three_check(D,F,G)
    return Tours(tuple(D),tuple(F),tuple(G),L,2*k,T,A,pre.original_ids,pad,pre.trivial,side)
