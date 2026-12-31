"""Exact PM enumeration and rational rank check, separate from the fast candidate search."""
from itertools import combinations,product
from functools import lru_cache
from fractions import Fraction
from random import Random
from collections import Counter

def exact(n,E,p):
    N=2*n
    E=sorted(set(tuple(sorted(e)) for e in E))
    adj=[{i^1} for i in range(N)]
    for i,j in E:
        assert i<j and i^1!=j
        adj[i].add(j);adj[j].add(i)
    vid={a:i for i,a in enumerate(E)}
    @lru_cache(None)
    def calc(W):
        if not W:return 0
        i=(W&-W).bit_length()-1
        vals=[calc(W^(1<<i)^(1<<j))+(p[i//2] if i^1==j else 0) for j in adj[i] if W>>j&1]
        return max(vals,default=-sum(p)-1)
    def pm(W):
        if not W:yield 0,();return
        i=(W&-W).bit_length()-1
        for j in sorted(adj[i]):
            if W>>j&1:
                for v,Q in pm(W^(1<<i)^(1<<j)):
                    if i^1==j:yield v+p[i//2],Q
                    else:yield v,Q+(vid[(i,j)],)
    W=(1<<N)-1
    h=[]
    for k in [2,4]:
        v=[calc(W^sum(1<<x for x in S)) for S in combinations(range(N),k)]
        h.append(sum(p)-min(x for x in v if x>=0))
    basis={};hist=Counter();last=0
    for value,Q in sorted(pm(W),reverse=True):
        d=sum(p)-value
        r={i:Fraction(1) for i in Q}
        while r:
            a=min(r);z=r[a]
            if a not in basis:
                basis[a]={i:q/z for i,q in r.items()}
                hist[d]+=1;last=d;break
            for i,b in basis[a].items():
                t=r.get(i,0)-z*b
                if t:r[i]=t
                else:r.pop(i,None)
    return last,h[0],max(h),dict(hist)

def ring(n):
    return {tuple(sorted((2*i+1,2*((i+j)%n)))) for i in range(n) for j in [-1,1]}
def run():
    for n in range(4,13):
        L,h,H,ranks=exact(n,ring(n),[1]*n)
        print(n,L,h,H,ranks)
        assert (L,h,H)==(n,n//2+1,n)
    X=[(i,j) for i,j in combinations(range(6),2) if i^1!=j]
    cases=0;best=0
    for m in range(1<<len(X)):
        E=[e for i,e in enumerate(X) if m>>i&1]
        for k in (1,2,3):
            L,h,H,_=exact(3,E,[1]*k+[0]*(3-k))
            assert L<=H and L<=2*h
            best=max(best,L/h)
            cases+=1
    print('n=3 tested',cases,'maximum L/h2',best)
    for hubs in [1,2]:
        r=Random(9394+hubs)
        checked=0
        for n in [4,5,6]:
            # Two exceptional pairs may be connected directly; remaining components
            # attach to at most one hub each except for one shared two-vertex part.
            X=[]
            for i,j in combinations(range(2*n),2):
                if i^1==j:continue
                if i>=2*hubs and (i^j)&1==0:continue
                if hubs==2 and i<4<=j and j>=6 and (i//2)!=(j//2)%2:continue
                if hubs==2 and i>=4 and (i//2==2 or i//2%2!=j//2%2):continue
                X.append((i,j))
            for it in range(120):
                p=[r.randrange(10) for _ in range(n)]
                E=[e for e in X if r.random()<.42]
                L,h,H,_=exact(n,E,p)
                assert L<=(2*h if hubs==1 else 3*H)
                checked+=1
        print('exceptional pairs',hubs,'tested',checked)
if __name__=='__main__':run()

