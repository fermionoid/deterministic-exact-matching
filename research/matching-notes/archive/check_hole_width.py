"""Independent matching enumeration for hole_width. Integer-only tests."""
from collections import Counter
from functools import lru_cache
from itertools import product
from random import Random
from hole_width import Width,filter_cost


def brute(n,E):
    A=[[] for _ in range(n)]
    for i,(x,y,c) in enumerate(E):
        A[x].append((i,y,c));A[y].append((i,x,c))
    @lru_cache(None)
    def go(V):
        if not V:return Counter({0:1})
        bit=V&-V
        vals=Counter()
        for _,y,c in A[bit.bit_length()-1]:
            if not V>>y&1:continue
            for v,m in go(V^bit^(1<<y)).items():
                vals[c+v]+=m
        return vals
    full=(1<<n)-1
    return [go(full^(1<<i)) for i in range(n)] if n%2 else go(full)


def loss(E,S,L,p):
    t=0
    for v,A in enumerate(S):
        if not A:continue
        vals=[w+p[a^b^v] for a,b,w in E if a==v or b==v]
        if not vals:continue
        x,y=min(vals),max(vals)
        if not L[v]:t+=y-x
        else:t+=max(0,min(L[v])-x)+max(0,y-max(L[v])-1)
    return t


def trial(n,E,L,rng,*,exhaustive=False,extra=False):
    S=brute(n,E)
    if any(not A and not any(i in (x,y) and S[i^x^y] for x,y,_ in E)
           for i,A in enumerate(S)):return Counter(skips=1)
    ans={v+d for i,R in enumerate(S) for v in R for d in L[i]}
    count=Counter(cases=1,matchings=sum(sum(m.values()) for m in S))
    sources=[None]
    if extra:sources.extend([[0]*n,[rng.randint(-1,1) for _ in L]])
    for s in sources:
        W=Width(n,E,L,s)
        assert W.K==loss(E,S,L,W.p)
        if s is None:
            count["saved"]+=int(W.K<sum(bool(a) and 0 not in opts for a,opts in zip(S,L)))
            if exhaustive:
                assert W.K==min(loss(E,S,L,p) for p in product(range(-2,3),repeat=n))
                count["optimal"]+=1
        result=W.solve(exhaust=True)
        assert set(result)==ans,(E,L,s,W.p,W.K,ans,result)
        for t,(h,d,N) in result.items():
            assert d in L[h] and sum(E[f][2] for f in N)+d==t
            assert sorted([h]+[v for f in N for v in E[f][:2]])==list(range(n))
        count.update(W.count)
        count["totals"]+=len(result)
    return count


def main():
    rng=Random(65573)
    count=Counter()
    for n in (1,3,5,7,9,11,13):
        for rep in range(70 if n<11 else 35):
            E=[]
            for i in range(n):
                for j in range(i):
                    if i-j==1 or rng.random()<2.2/n:
                        c=rng.randrange(2) if rep%5 else i%2
                        E.append((i,j,c))
                        if rng.random()<.075:E.append((j,i,1-c))
            L=[rng.choice([[],[],[0],[1],[0,1],[0]]) for _ in range(n)]
            if rep%3==0:L=[[0] if rng.randrange(4) else [] for _ in range(n)]
            count+=trial(n,E,L,rng,exhaustive=(n<=5 and rep<20),extra=(n<=7 or rep%7==0))
    print("random",count,flush=True)
    stress=Counter()
    for shift in (0,1):
        for r in (2,3,5,7):
            E=[]
            for a in (1,2*r+1):
                E.append((0,a,shift))
                for j in range(2*r):E.append((a+j,a+(j+1)%(2*r),j%2))
            stress+=trial(4*r+1,E,[[0]]*(4*r+1),rng)
            E=[(0,1,shift),(1,2,1-shift),(2,3,shift)]
            E.extend((3+i,3+(i+1)%(2*r),i%2) for i in range(2*r))
            stress+=trial(2*r+3,E,[[0]]*(2*r+3),rng)
    print("layer shifts",stress,flush=True)
    rev=Counter()
    for n in range(0,9,2):
        for rep in range(20):
            E=[(i,j,rng.randrange(2)) for i in range(n//2) for j in range(n//2,n)
               if j-i==n//2 or rng.random()<.7]
            S=brute(n,E)
            r=rng.randrange(n//2+1)
            T={q for q in range(r+1) if rng.random()<.55}
            for side in (None,range(n//2)):
                res=filter_cost(n,E,r,T,bip_side=side)
                ok={z for z in S if z<=r and z not in T}
                assert bool(ok)==(res is not None)
                if res is not None:assert res[0] in ok
                rev[bool(ok)]+=1
    print("reverse",rev)


if __name__=="__main__":main()
