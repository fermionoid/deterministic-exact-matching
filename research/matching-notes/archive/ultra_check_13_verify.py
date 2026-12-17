"""Independent PM enumeration and elimination of the ORIGINAL potential inequalities."""
from random import Random
from itertools import combinations, product, combinations_with_replacement
from fractions import Fraction
from math import gcd
from functools import lru_cache
from collections import Counter
import spine_parity as paper


@lru_cache(maxsize=30000)
def feasible(n,edges,S):
    # Fourier-Motzkin over Q. No auxiliary copies of vertices, shortest
    # paths, or search over integer grids.
    if not S or all(e is None for e in S):return True
    def add(D,t,w):
        f=0
        for v in t:f=gcd(f,v)
        if not f:return w>=0
        if f>1:
            t=tuple(v//f for v in t)
            w=Fraction(w,f)
        if t not in D or w<D[t]:D[t]=w
        return True
    D={}
    for e,(u,v,w) in enumerate(edges):
        t=tuple(int(j==u or j==v) for j in range(n))
        assert add(D,t,w)
        if e in S:
            assert add(D,tuple(-x for x in t),-w)
    for _ in range(n):
        smaller={};up=[];lo=[]
        for t,w in D.items():
            if t[-1]>0:up.append((t,w))
            elif t[-1]<0:lo.append((t,w))
            else:assert add(smaller,t[:-1],w)
        for (a,p),(b,q) in product(up,lo):
            u,v=a[-1],-b[-1]
            t=tuple(v*x+u*y for x,y in zip(a[:-1],b[:-1]))
            if not add(smaller,t,v*p+u*q):return False
        D=smaller
    return True


def enumerate_pm(n,E):
    adj=[[] for _ in range(n)]
    for e,(u,v,c,p) in enumerate(E):
        adj[u].append((v,e));adj[v].append((u,e))
    def visit(t):
        if not t:
            yield ()
            return
        x=(t&-t).bit_length()-1
        for y,e in adj[x]:
            if t>>y&1:
                for tail in visit(t^(1<<x)^(1<<y)):
                    yield (e,)+tail
    return visit((1<<n)-1)


def check(n,E,S,C,rows=None,deep=True):
    if rows is None:rows=list(enumerate_pm(n,E))
    wmin={}
    for M in rows:
        p=sum(E[i][3] for i in M)%2
        w=sum(E[i][2] for i in M)
        if p not in wmin or w<wmin[p]:wmin[p]=w
    got=paper.solve(n,E,S)
    assert {p:c for p,(c,m) in got.items()}==wmin,(n,E,S,got,wmin)
    for p,(w,M) in got.items():
        assert all(0<=j<len(E) for j in M)
        assert sorted(x for j in M for x in E[j][:2])==list(range(n))
        assert sum(E[j][3] for j in M)%2==p and sum(E[j][2] for j in M)==w
    C['input']+=1
    C['both']+=int(len(got)==2)
    C['none']+=int(not got)
    C['witness']+=len(got)
    if not deep:return
    z=paper.potential2(n,E,S)
    want=feasible(n,tuple(e[:3] for e in E),tuple(S))
    assert want==(z is not None),(n,E,S,z,want)
    if want:
        C['potential']+=1
        C['half']+=int(any(x%2 for x in z))
        for j,(u,v,c,_) in enumerate(E):
            assert z[u]+z[v]<=2*c
            if j in S:assert z[u]+z[v]==2*c
    else:C['infeasible']+=1
    C['reduced_cap']+=int(paper.guaranteed_cap(n,E,S)<(n+1)//2)


def small():
    C=Counter()
    check(0,[],[],C);check(1,[],[],C)
    for k in range(5):
        for t in combinations_with_replacement(list(product((-1,0,1),(0,1))),k):
            E=[(1,0,w,p) for w,p in t]
            for e in [None]+list(range(k)):check(2,E,[e],C)
    print('tiny',dict(C),flush=True)
    C=Counter()
    pairs=list(combinations(range(4),2))
    opt=[None]+list(product((-1,0,1),(0,1)))
    for values in product(opt,repeat=6):
        E=[(u,v,w[0],w[1]) for (u,v),w in zip(pairs,values) if w is not None]
        choices=[[None]+[j for j,e in enumerate(E) if e[:2]==(x,x+1)] for x in range(3)]
        rows=list(enumerate_pm(4,E))
        for S in product(*choices):check(4,E,S,C,rows)
    print('all four',dict(C),flush=True)


def mixed():
    R=Random(719312)
    C=Counter()
    for t in range(1800):
        n=R.choice([3,5,6,6,7,8,8,9,10,10,12])
        S=[];E=[]
        y=[R.choice([0,-2,1<<257,-(1<<303)]) for _ in range(n)]
        for i in range(n-1):
            if R.randrange(4)==0:
                S.append(None)
            else:
                S.append(len(E))
                E.append((i+1,i,y[i]+y[i+1],R.randrange(2)))
        for h in range(R.randrange(3*n+1)):
            u,v=R.sample(range(n),2)
            w=R.choice([0,0,1,7,1<<175] if t%2 else [0,-1,2,-3,1<<321,-(1<<400)])
            E.append((u,v,w+y[u]+y[v],R.randrange(2)))
        check(n,E,S,C)
    print('mixed',dict(C),flush=True)
    C=Counter()
    n=16
    E=[(i,i+1,0,(i//3)%2) for i in range(n-1)]
    E.extend((i,i+2,i%3,i%2) for i in range(n) if i%4<2)
    S=list(range(n-1))
    assert paper.guaranteed_cap(n,E,S)==7
    # The four even chords have eight distinct one-vertex runs.
    assert [E[n-1+2*j][:2] for j in range(4)]==[(0,2),(4,6),(8,10),(12,14)]
    check(n,E,S,C)
    # Force two odd paths and original signed costs with a common potential.
    n=18;S=[];E=[]
    y=[(-1)**i*(1<<200)+i*i for i in range(n)]
    for i in range(n-1):
        if i==6:S.append(None);continue
        S.append(len(E))
        E.append((i,i+1,y[i]+y[i+1],i%2))
    for u,v,p in [(0,17,1),(2,11,1),(6,7,0),(6,7,1)]:
        E.append((u,v,y[u]+y[v]+p,p))
    assert paper.guaranteed_cap(n,E,S)==8
    check(n,E,S,C)
    print('active cap',dict(C),flush=True)


def interval_test():
    for n in range(14):
        for L in range(n//2+3):
            truth=[]
            for m in range(1,1<<n):
                z=format(m,'0%db'%n)
                if z.count('1')%2==0 and len(z.replace('0',' ').split())<=L:
                    truth.append(m)
            assert sorted(paper.intervals(n,L))==truth
    print('interval generator n=0..13 OK')


if __name__=='__main__':
    import sys
    if len(sys.argv)==1 or sys.argv[1]=='small':small()
    if len(sys.argv)==1 or sys.argv[1]=='mixed':
        interval_test()
        mixed()
