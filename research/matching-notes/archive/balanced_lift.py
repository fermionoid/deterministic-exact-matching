"""Convolution lift with one common lower bound on the reference path.
Use physical graph vertices 0=u0,1=w1,2=u1,...,2n=un,2n+1=o.
An edge is (tail,head,is_red), in that order into the list. H comes first.
"""
from itertools import product,combinations
from collections import Counter,defaultdict
import random,sys

def base(n):
    return [(i,i+1,1-i%2) for i in range(2*n+1)]+[(0,2*n+1,0)]
def tables(n,E,r):
    o=2*n+1
    assert E[:2*n+2]==base(n)
    rows=[(i,t) for i in range(1,2*n) for t in range(n+2)]+[(0,n+1),(2*n,0),(o,r)]
    cols=[(j,t) for j in range(o) for t in range(n+1)]
    L=len(cols)
    assert len(rows)==L
    C={key:i for i,key in enumerate(cols)}
    G=defaultdict(list)
    for h,(i,j,c) in enumerate(E):
        G[i].append((j,h,c,1));G[j].append((i,h,c,-1))
    adj=[]
    for i,t in rows:
        adj.append([(C[j,t-c],h,d) for j,h,c,d in G[i] if (j,t-c) in C])
    return rows,cols,adj

def project(n,E,r,matched):
    a=Counter(matched)
    assert sum(a.values())==(2*n+1)*(n+1)
    z=[a[i]-(n+1 if i<2*n else 0) for i in range(len(E))]
    assert sum(x*c for x,(_,_,c) in zip(z,E))==r
    d=[0]*(2*n+2)
    for x,(s,t,c) in zip(z,E):d[s]+=x;d[t]+=x
    assert d==[1]*len(d)
    return z
def real(n,E,r):
    g=defaultdict(list)
    for h,(a,b,c) in enumerate(E):
        g[a].append((b,h,c));g[b].append((a,h,c))
    def step(U,k,F):
        if not U:
            if k==0:yield frozenset(F)
            return
        j=min(U)
        for b,h,c in g[j]:
            if b in U and k>=c:yield from step(U-{j,b},k-c,F+[h])
    return set(step(set(range(2*n+2)),r,[]))

def fibers(n,E,r,maximum=100000):
    rows,cols,adj=tables(n,E,r)
    base_support=set(range(2*n))
    V=real(n,E,r)
    words=defaultdict(int);sg=Counter();bad=Counter();total=0;span=Counter()
    L=len(cols)
    out=[None]*L
    def step(U,W):
        nonlocal total
        if not U:
            total+=1
            if total>maximum:raise OverflowError(total)
            z=project(n,E,r,[h for i,h,d in out])
            span.update([min(z)])
            if min(z)<0:return
            T=frozenset(i for i,y in enumerate(z) if y)
            assert T in V
            words[T]+=1
            parity=sum(d<0 for i,h,d in out)+sum(j>k for a,(j,h,d) in enumerate(out) for k,_,_ in out[a+1:])
            sg[T]+=(-1)**parity
            return
        C=None
        for i in U:
            opt=[a for a in adj[i] if a[0] in W]
            if not opt:return
            if C is None or len(opt)<len(C):
                C=opt;p=i
                if len(C)==1:break
        for a in C:
            out[p]=a
            step(U-{p},W-{a[0]})
    step(set(range(L)),set(range(L)))
    minimal={S for S in V if not any(T-base_support<S-base_support for T in V)}
    assert all(abs(sg[S])==1 for S in minimal)
    return V,words,sg,span

def pairings(A):
    if not A:yield ();return
    a=A[0]
    for i,b in enumerate(A[1:],1):
        for F in pairings(A[1:i]+A[i+1:]):yield ((a,b,1),)+F
def samples(n):
    for U in pairings(tuple(range(0,2*n+2,2))):
        for V in pairings(tuple(range(1,2*n+2,2))):
            yield base(n)+list(U)+list(V)
def check(maxn=5,count=100):
    stat=Counter()
    for n in range(1,maxn+1,2):
        for ti,E in enumerate(samples(n)):
            if ti>=count:break
            for r in range(1,n+1):
                try:S,W,sg,span=fibers(n,E,r)
                except OverflowError:
                    stat['large']+=1;continue
                stat['targets']+=1
                stat['real']+=len(S)
                stat['attained']+=len(W)
                stat['nonzero']+=sum(bool(sg[t]) for t in S)
                stat['lift']+=sum(span.values())
                stat['bad']+=sum(a for i,a in span.items() if i<0)
                if set(W)!=S and not stat['lost']:
                    print('not all',n,E,r,S-set(W),flush=True);stat['lost']+=1
        print('through',n,stat,flush=True)

if __name__=='__main__':check(*map(int,sys.argv[1:]))
