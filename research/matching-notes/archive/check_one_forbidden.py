"""Reference enumeration for the forbidden hole theorem and the hub reduction."""
from itertools import combinations
from random import Random
from paired_minors_search import Case
from one_forbidden_hole import Solver, hub


def witness(n,E,rows,b=None):
    for w,M in rows.items():
        V=[v for i in M for v in E[i][:2]]
        assert len(set(V))==len(V)==n-(b is not None)
        if b is not None:assert b in V
        assert sum(E[i][2] for i in M)==w


def verify(seed=31991,limit=150):
    rng=Random(seed)
    covered=near=full=labels=interiors=0
    for n in range(1,14,2):
        for r in range(limit):
            E=[]
            for u,v in combinations(range(n),2):
                if (r%2==0 and v-u in (1,n-1)) or rng.random()<.34:
                    for i in range(1+int(rng.random()<.12)):
                        E.append((u,v,rng.randrange(2)))
            g=Case(n,E)
            Q=[g.rec(g.full^(1<<h)) for h in range(n)]
            g.rec.cache_clear()
            D={i for i,R in enumerate(Q) if R}
            if len(D|{v for e in E if D.intersection(e[:2]) for v in e[:2]})<n:continue
            covered+=1
            s=Solver(n,E)
            for b in (range(n) if r%8==0 else [rng.randrange(n)]):
                cost={w for j,R in enumerate(Q) if b!=j for w,M in R}
                rows=s.avoid(s.V,b)
                assert set(rows)==cost,(n,E,b,cost,rows)
                witness(n,E,rows,b)
                if Q[b]:
                    a,d=Q[b][0][0],Q[b][-1][0]
                    interiors+=max(0,d-a-1)
                    assert set(range(a+1,d))<=cost
                near+=sum(len(R) for j,R in enumerate(Q) if b!=j)
                z=rng.randrange(2)
                F=E+[(n,v,z) for v in range(n) if v!=b]
                F.extend((n,b,rng.randrange(2)) for i in range(r%3))
                want=Case(n+1,F)
                got=hub(n+1,F,n,b,z)
                assert set(got)=={c for c,M in want.pm},(F,b,z,got)
                witness(n+1,F,got)
                labels+=len(got)
                full+=len(want.pm)
                want.rec.cache_clear()
        print(n,covered,near,full,labels,interiors,flush=True)


def special(k):
    # Disjoint alternating squares on J with increment 2. The hub b
    # can enter any of the cycles via cost one. All ties matter.
    E=[]
    for i in range(k):
        a=4*i
        for j in range(4):
            E.extend([(a+j,a+(j+1)%4,j%2),(4*k,a+j,1)])
    s=Solver(4*k+1,E)
    L=s.pm(s.V-{4*k})
    R=s.pm(s.V-{4*k},True)
    I=s.interior(s.V,4*k,L,R)
    assert set(range(1,2*k))<=I.keys()
    witness(4*k+1,E,I,4*k)
    print("square family",k,"interior",len(I))

if __name__=="__main__":
    verify()
    for k in (2,8,24):special(k)
