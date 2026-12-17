"""Independent Pfaffian polynomial/rank and path transversal on four terminals.
Phase is ((3+4i)/5)^l, l integral. This unit has infinite order (rational
nonintegral 2*real part), so a route is real exactly for zero net exponent.
"""
from itertools import combinations
from functools import lru_cache
from random import Random
from collections import Counter

@lru_cache(None)
def im(k):
    # (-k) means complex conjugate of (3+4i)^k
    if k<0:return -im(-k)
    if k==0:return 0
    if k==1:return 4
    return 6*im(k-1)-25*im(k-2)

def record(r,E):
    h=2*r
    U=(1<<h)-1
    X=range(h,h+4)
    g=[[] for _ in range(h+4)]
    for j,(u,v,c) in enumerate(E):
        g[u].append((v,j,c))
        g[v].append((u,j,c))
    @lru_cache(None)
    def pm(M):
        if M==0:return [(0,0,1)]
        a=(M&-M).bit_length()-1
        M^=1<<a
        out=[]
        for b,j,c in g[a]:
            if M>>b&1:
                s=(-1)**(M&((1<<b)-1)).bit_count()
                for e,k,l in pm(M^(1<<b)):
                    out.append((e+5**j,k+c,l*s))
        return out
    P=pm(U)
    diff={}
    for a,b in combinations(X,2):
        # Uniform denominator 5^(2(2r+1)), with |l| <= 2 on physical edges.
        d={}
        for m,i,x in pm(U|(1<<a)|(1<<b)):
            for n,j,y in P:
                delta=i-j
                val=x*y*im(delta)*5**(4*r+2-abs(delta))
                if val:d[m+n]=d.get(m+n,0)+val
        diff[a,b]={m:x for m,x in d.items() if x}
    rank=2 if any(diff.values()) else 0
    a,b,c,e=X
    coeff={}
    for s,p,q in [(1,(a,b),(c,e)),(-1,(a,c),(b,e)),(1,(a,e),(b,c))]:
        for m,x in diff[p].items():
            for n,y in diff[q].items():
                coeff[m+n]=coeff.get(m+n,0)+s*x*y
    if any(coeff.values()):rank=4
    supports=set()
    def walk(a,v,B,C):
        for u,j,w in g[v]:
            if j<r:continue
            if u<h:
                if not B>>(u//2)&1:walk(a,u^1,B|(1<<(u//2)),C+w-E[u//2][2])
            elif u>a and C+w!=0:supports.add(B|(1<<(u-r)))
    for a in X:walk(a,a,1<<(a-r),0)
    assert not supports or rank>0
    tau=next(k for k in range(4) if any(all(s & sum(1<<b for b in B) for s in supports)
                       for B in combinations(range(r+4),k)))
    return len({y for x,y,z in P})>1,rank,tau

if __name__=='__main__':
    rng=Random(241)
    stats=Counter()
    for r in (2,3,4,5):
        for it in range(2300):
            h=2*r
            cost=lambda:rng.randrange(-2,3)
            E=[(2*i,2*i+1,cost()) for i in range(r)]
            for u,v in combinations(range(h),2):
                if u//2!=v//2 and rng.randrange(h)<2:E.append((u,v,cost()))
            for x in range(h,h+4):
                for a in rng.sample(range(h),1+rng.randrange(2)):E.append((a,x,cost()))
            if it%4==0:E.append((*sorted(rng.sample(range(h,h+4),2)),cost()))
            if it%5==0:E.append((*rng.choice(E)[:2],cost()))
            stats[record(r,E)]+=1
    print(sum(stats.values()),sorted(stats.items()))

