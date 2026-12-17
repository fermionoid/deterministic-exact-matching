"""Rank-one parity test and exact price adjustment for a fixed splitting."""
from itertools import combinations
from parity_merge import Merge,ids,card

def defects(M,minimum=None):
    """For each ordered hole pair cache the ordinary minimum completion price."""
    if minimum is None:minimum=M.minimum
    by={}
    for u in range(M.n):
        for e,f in combinations(ids(M.inc[u]),2):
            B=M.ends[e]|M.ends[f]
            if card(B)!=3:continue
            for v in ids(M.V^B):
                U=B|1<<v
                if U not in by:by[U]=minimum(U)
                A=by[U]
                if A is not None:
                    P=A|1<<e|1<<f
                    yield u,v,e,f,M.value(P),P

def potential(n,D,S,T,scale=1):
    """Given incidence bits S[u] as bitmask, repel every false determinant by price."""
    A={}
    for u,v,e,f,w,F in D:
        if (S[u]>>e^S[u]>>f)&1:
            a=(w-T)*scale-1
            if (u,v) not in A or A[u,v][0]>a:A[u,v]=(a,e,f,F)
    h=[0]*n
    p=[None]*n
    for k in range(n):
        last=None
        for (u,v),(w,e,f,F) in A.items():
            if h[v]>h[u]+w:
                h[v]=h[u]+w
                p[v]=u,e,f,F,w
                last=v
        if last is None:return h,None
    if not n:return [],None
    for _ in range(n):last=p[last][0]
    cyc=[]
    v=last
    while True:
        u,e,f,F,w=p[v]
        cyc.append((u,v,e,f,F,w))
        v=u
        if v==last:break
    assert sum(r[-1] for r in cyc)<0
    return None,cyc[::-1]

def split(M,adjust=0):
    S=[0]*M.n
    for i,(u,v,c,p) in enumerate(M.E):
        a=adjust>>i&1
        S[u]|=a<<i
        S[v]|=(p^a)<<i
    return S

def search(M,T,D=None,limit=None,scale=1):
    """Branch on certificates of failure, then contract incidence equalities."""
    if D is None:D=list(defects(M))
    # The equations at each split involve two edge variables only.
    m=len(M.E)
    clk=0
    from functools import lru_cache
    @lru_cache(None)
    def solve(labels,value):
        nonlocal clk
        clk+=1
        if limit is not None and clk>limit:raise OverflowError
        S=split(M,value)
        h,C=potential(M.n,D,S,T,scale)
        if C is None:return value,h
        need=set()
        for u,v,e,f,F,w in C:
            a=labels[e];b=labels[f]
            if a>b:a,b=b,a
            if a!=b:need.add((a,b))
        for a,b in sorted(need):
            flip=sum(1<<i for i,l in enumerate(labels) if l==b)
            z=solve(tuple(a if l==b else l for l in labels),value^flip)
            if z is not None:return z
        return None
    try:return solve(tuple(range(m)),0),clk
    except OverflowError:return 'unknown',clk

def det(columns):
    b={}
    for x in columns:
        while x and x.bit_length() in b:x^=b[x.bit_length()]
        if not x:return 0
        b[x.bit_length()]=x
    return 1

def parity_basis(M,S,F,bit):
    extra=1<<M.n
    P=[]
    for i in ids(F):
        a,b,_,_=M.E[i]
        for u in [a,b]:
            P.append((1<<u)|(extra if S[u]>>i&1 else 0))
    P.append(M.V|((1^bit)*extra))
    assert len(P)==M.n+1
    return det(P)

def build(case,full=False):
    from exchange_atlas import Atlas
    A=Atlas(*case)
    if len(A.true[0])<2:return
    n,E,sig=case
    M=Merge(n,[(a,b,c,sig>>i&1) for i,(a,b,c) in enumerate(E)])
    x,y=sorted(A.true[0].values())
    D=list(defects(M))
    print('Order,size,defects,costs',M.n,len(E),len(D),x[0],y[0],flush=True)
    for goal in (M.value(y[1]),M.value(y[1])-1,M.value(x[1])):
        z,ct=search(M,goal,D,20000)
        print(goal,ct,str(z)[:100],flush=True)
        if z is not None and z!='unknown' and full:
            S=split(M,z[0])
            for F in combinations(range(len(E)),M.n//2):
                G=sum(1<<i for i in F)
                val=M.value(G)+sum(z[1][v] for i in F for v in M.E[i][:2])-sum(z[1])
                if parity_basis(M,S,G,M.label(y[1])) and val<=goal:
                    assert M.union_points(G)==M.V
                    assert M.label(G)==M.label(y[1])

if __name__=='__main__':
    from exchange_atlas import hard
    from grid_barrier import sample,rev
    from grid_frozen import two
    build(hard())
    build(sample(2))
    build(rev(3))
