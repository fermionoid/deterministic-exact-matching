"""Check the one-coordinate extension directly, without a matroid parity oracle."""
from defect_gauge import *
from random import Random
from itertools import permutations
from collections import Counter

def check_small(n,E,rng):
    M=Merge(n,E)
    D=list(defects(M))
    T=(rng.randrange(-6,6)<<len(E))+(1<<len(E))-1
    tests=0
    raw=0
    for z in range(1<<len(E)):
        S=split(M,z)
        h,C=potential(n,D,S,T,max(n,1))
        raw+=1
        if z<4 or z==(1<<len(E))-1:
            for F in combinations(range(len(E)),n//2):
                P=sum(1<<e for e in F)
                miss=list(ids(M.V^M.union_points(P)))
                for bit in range(2):
                    if not miss:out=M.label(P)==bit
                    elif len(miss)==1:
                        u,= [i for i in range(n) if card(M.inc[i]&P)==2]
                        out=card(S[u]&P)%2
                    else:out=0
                    assert parity_basis(M,S,P,bit)==out
                    if out and miss and h is not None:
                        d=n*M.value(P)+sum(h[v] for i in F for v in E[i][:2])-sum(h)
                        assert d>n*T
                    tests+=1
        if C is None:break
    z,calls=search(M,T,D,scale=max(n,1))
    assert (z is not None)==(C is None)
    return int(z is not None),tests,calls,raw

def rings():
    E=[(a,b+9,int(a//3!=b//3),int(abs(a//3-b//3)==2)) for a in range(9) for b in range(9)]
    M=Merge(18,E)
    counts=Counter()
    def direct(a):return 9*a+a
    for pi in permutations(range(9)):
        W=0;s=0
        for a,b in enumerate(pi):
            _,_,w,p=E[9*a+b]
            W+=w;s^=p
        counts[W,s]+=1
    assert min(w for w,p in counts if p)==3
    X=sum(1<<direct(i) for i in range(9))
    cases=0
    for right in [0,1]:
        for u in range(9):
            for v in range(9):
                if u%3==v%3:continue
                j=(u+3*(-1 if right else 1))%9
                e=9*j+u if right else 9*u+j
                f=9*v+j if right else 9*j+v
                F=X^(1<<direct(v))^(1<<direct(j))^(1<<e)^(1<<f)
                assert card(F)==9 and M.value(F)>>81<=2
                assert M.union_points(F)==M.V^(1<<(v+9*right))
                S=[0]*18
                S[u+9*right]=1<<e
                for bit in [0,1]:assert parity_basis(M,S,F,bit)
                cases+=1
    print('18-point PM (cost,parity):',sorted(counts.items()),'two-way defects:',cases)

def main():
    rng=Random(144341)
    stat=[0,0,0,0]
    for i in range(160):
        n=rng.choice([0,2,4,6,8])
        E=[]
        if n:
            for j in range(rng.randrange(1,10)):
                a,b=rng.sample(range(n),2)
                E.append((a,b,rng.randrange(-4,6),rng.randrange(2)))
        r=check_small(n,E,rng)
        stat=[a+b for a,b in zip(stat,r)]
    print('160 graphs, feasible / determinant tests / search states / exhaustive probes',stat,flush=True)
    rings()
if __name__=='__main__':
    if not __debug__:raise RuntimeError("run with assertions")
    main()
