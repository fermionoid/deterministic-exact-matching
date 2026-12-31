"""Compare global witnesses with direct enumeration and exercise synthetic rows."""
from collections import Counter
from itertools import combinations
from random import Random
from paired_minors_search import Case
from many_forbidden import Many,hub


def check(n,E,L,d,run_hub=True):
    g=Case(n,E)
    Q=[g.rec(g.full^(1<<h)) for h in range(n)]
    g.rec.cache_clear()
    D={i for i,R in enumerate(Q) if R}
    if len(D|{v for e in E if D.intersection(e[:2]) for v in e[:2]})<n:return Counter()
    truth={w+c for h,R in enumerate(Q) for w,M in R for c in L[h]}
    s=Many(n,E)
    got=s.solve(L,d,verify_all=True)
    assert truth==set(got),(n,E,L,d,truth,got)
    for w,(h,f,M) in got.items():
        assert sorted(v for i in M for v in E[i][:2])+[h]==sorted(set(range(n))-{h})+[h]
        assert f in L[h] and w==f+sum(E[i][2] for i in M)
    if run_hub:
        G=E+[(h,n,c) for h in range(n) for c in L[h]]
        for o in (n,0):
            H=[(o if u==n else n if u==o else u,o if v==n else n if v==o else v,c) for u,v,c in G]
            rows=hub(n+1,H,o,d)
            assert set(rows)==truth
            for t,M in rows.items():
                assert sorted(v for i in M for v in H[i][:2])==list(range(n+1))
                assert sum(H[i][2] for i in M)==t
    return s.count+Counter(cases=1,solutions=len(got),near=sum(len(R) for R in Q),
            full=sum(len(R)*len(L[i]) for i,R in enumerate(Q)),**{"k"+str(len(s.bad)):1})


def random_cases(seed=441231):
    rng=Random(seed)
    total=Counter()
    for n in range(1,14,2):
        for r in range(95 if n<=9 else 40):
            E=[(u,v,rng.randrange(2)) for u,v in combinations(range(n),2)
                if (r%2==0 and v-u in (1,n-1)) or rng.random()<.3
                for j in range(1+int(rng.random()<.15))]
            d=rng.randrange(2)
            F=set(rng.sample(range(n),rng.randrange(min(n,4)+1)))
            L=[(1-d,)*rng.randrange(2) if i in F else ((d,1-d) if rng.random()<.33 else (d,)) for i in range(n)]
            total+=check(n,E,L,d,r%4==0)
        print(n,total,flush=True)


def chain(k,side,blocks=1):
    # Root, long entrance path then several disjoint even blocks. In each
    # block only the first and last k+1 values are real when m>2*k+1.
    length=0 if side==0 else k+3
    m=2*k+5
    n=1+2*length+2*m*blocks
    E=[(u,u+1,int((u%2==0)==(side>0))) for u in range(2*length)]
    for i in range(blocks):
        v=1+2*length+2*m*i
        E.append((2*length,v,0))
        for j in range(2*m):
            E.append((v+j,v+(j+1)%(2*m),j%2))
            if j<2*k:E.append((v+j,v+(j+1)%(2*m),1-j%2))
    if side==0:
        for i in range(k):E.extend([(0,n+2*i,0),(n+2*i,n+2*i+1,0)])
        n+=2*k
        bad={n-1-2*i for i in range(k)}
    else:bad=set(range(2,2*k+1,2))
    L=[() if i in bad else (0,) for i in range(n)]
    total=check(n,E,L,0,False)
    assert total[('inside','prefix_low','prefix_high')[side]]>0
    if blocks==2:
        s=Many(n,E)
        D={v for v in s.V if s.pm(s.V-{v}) is not None}
        s.D=D;s.bad=bad;s.default=0
        R=s.V-{0}
        M=frozenset(f for f,(u,v,c) in enumerate(E) if u in bad or v in bad)
        R=R-set(s.mate(M))
        parts=s.parts(R)
        assert len(parts)==2
        tables=[s.tail(Q,k) for Q in parts]
        h,d,N=s.realize(parts,tables,[k+1,k+1],M,0,0)
        assert s.value(N)+d==s.value(M)+2*k+2 and h not in bad and s.count['shift']==1
        total['shift']+=1
    print("chain",n,k,side,blocks,total,flush=True)

def stack_regression():
    import sys
    for k in (sys.getrecursionlimit()+1,70):
        n=2*k+1
        s=Many(n,[(u,u+1,0) for u in range(n-1)])
        F=frozenset(range(2,n,2))
        answer=frozenset(range(1,n-1,2))
        assert list(s.partial(s.V-{0},F,frozenset()))==[(frozenset(),answer)]
        if k==70:
            limit=sys.getrecursionlimit()
            try:
                sys.setrecursionlimit(64)
                assert s.solve([(0,)]+[()]*(n-1),0)=={0:(0,0,answer)}
            finally:
                sys.setrecursionlimit(limit)
        print("stack",n,"ok",flush=True)

if __name__=="__main__":
    stack_regression()
    for k in (0,1,2):
        for side in (1,-1,0):chain(k,side)
    chain(1,0,2)
    random_cases()
