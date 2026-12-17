"""Enumerate all matchings as independent cost reference, including ties."""
from random import Random
from itertools import combinations
from paired_minors_search import Case
from spine_parity import solve, potential2, guaranteed_cap, intervals


def verify(seed=197881):
    rng=Random(seed)
    total=systems=answers=cases=0
    for n in range(0,13,2):
        if n:
            for k in (1,2,4,7):
                assert set(intervals(n,k))=={m for m in range(1,1<<n)
                    if bin(m).count("1")%2==0 and len(bin(m)[2:].replace("0"," ").split())<=k}
        for r in range(100 if n<12 else 16):
            E=[]
            spine=[]
            y=[rng.randint(-7,8)<<(95 if r%9==1 else 0) for i in range(n)]
            for i in range(n-1):
                if rng.random()<.09:
                    spine.append(None)
                else:
                    spine.append(len(E))
                    E.append((i,i+1,y[i]+y[i+1],rng.randrange(2)))
            for u,v in combinations(range(n),2):
                if rng.random()<.31:
                    w=y[u]+y[v]+rng.randint(-5 if r%3==0 else 0,6)
                    E.append((u,v,w,rng.randrange(2)))
            z=potential2(n,E,spine)
            if r%3:assert z is not None
            if z is not None:systems+=1
            g=Case(n,[e[:3] for e in E])
            pmask=sum(p<<i for i,(_,_,_,p) in enumerate(E))
            want={}
            for w,m in g.pm:
                want.setdefault(bin(m&pmask).count("1")%2,w)
            ans=solve(n,iter(E),spine)
            assert {s:w for s,(w,m) in ans.items()}==want
            for s,(w,m) in ans.items():
                assert sorted(x for j in m for x in E[j][:2])==list(range(n))
                assert sum(E[j][3] for j in m)%2==s
                assert sum(E[j][2] for j in m)==w
            cases+=1
            answers+=len(ans)
            total+=len(g.pm)
            g.rec.cache_clear()
    for n in (18,26,80):
        E=[(u,u+1,0,0) for u in range(n-1)]+[(0,n-1,1,1)]
        assert guaranteed_cap(n,E,list(range(n-1)))==7
    print("graphs",cases,"feasible potentials",systems,"matchings",total,"parity optima",answers)

if __name__=="__main__":verify()
