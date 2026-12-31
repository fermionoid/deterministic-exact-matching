"""Reference all near matchings by enumeration, and check each output object."""
from itertools import combinations,product
from collections import Counter
from random import Random
from paired_minors_search import Case
from hole_pencil import Pencil,squarefree


def check(n,E):
    g=Case(n,E)
    ref=[g.rec(g.full^(1<<v)) for v in range(n)]
    g.rec.cache_clear()
    D={v for v,R in enumerate(ref) if R}
    if len(D|{v for e in E if D.intersection(e[:2]) for v in e[:2]})<n:return Counter()
    tmin=min(w for R in ref for w,M in R)
    tmax=max(w for R in ref for w,M in R)
    s=Pencil(n,E)
    A,B=s.solve()
    assert set(A)==set(range(tmin,tmax+1)) and set(B)==set(range(tmin+1,tmax+1))
    assert len({v for v,M in A.values()}|{j for j,M,N in B.values()})==len(A)+len(B)
    def verify(M,t):
        covered=[v for i in M for v in E[i][:2]]
        assert len(covered)==len(set(covered))==n-1
        h=next(iter(set(range(n))-set(covered)))
        assert (t,sum(1<<i for i in M)) in ref[h]
        return h
    for t,(v,M) in A.items():assert verify(M,t)==v
    for t,(j,M,N) in B.items():
        h=verify(M,t)
        k=verify(N,t-1)
        assert len(M-N)==len(N-M)==1
        assert set(E[next(iter(M-N))][:2])=={k,j}
        assert set(E[next(iter(N-M))][:2])=={h,j}
    return Counter(cases=1,levels=len(A),steps=len(B),near=sum(len(R) for R in ref),
                   defect=int(s.count["initial_defect"]>0))+s.count


def run(seed=88231):
    rng=Random(seed)
    total=Counter()
    for n in (1,3,5):
        U=list(combinations(range(n),2))
        for vals in product(range(3),repeat=len(U)):
            if n==5 and rng.randrange(75):continue
            E=[(v,u,c-1) for (u,v),c in zip(U,vals) if c]
            total+=check(n,E)
        print(n,total,flush=True)
    for n in (5,7,9,11,13,15):
        for i in range(70 if n<13 else 25):
            E=[]
            for u,v in combinations(range(n),2):
                if (i%2==0 and v-u in (1,n-1)) or rng.random()<.26:
                    for _ in range(1+int(rng.random()<.2)):
                        E.append((u,v,rng.randrange(2)) if rng.randrange(2) else (v,u,rng.randrange(2)))
            total+=check(n,E)
        print(n,total,flush=True)
    for n in (19,31,51):
        E=[(i,i+1,1-i%2) for i in range(n-1)]
        res=check(n,E)
        assert res["levels"]+res["steps"]==n
        print("path",n,res,flush=True)
    for d in (1,3,5):
        E=[]
        for i in range(d):
            v=4*i
            E.extend([(v,v+1,0),(v+1,v+2,1),(v+2,v+3,0),(v+3,v,1),(4*d,v,0)])
        print("squares",d,check(4*d+1,E),flush=True)


if __name__=="__main__":
    for g,ans in [([1],True),([0,1],False),([1,2,1],False),([4,0,1],True),
                  ([1,0,-2,0,1],False),([1,0,1,0,1],True)]:
        assert squarefree(g)==ans
    run()
