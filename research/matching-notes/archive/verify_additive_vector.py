"""Independent small-instance checks, including several simultaneous holes."""
from collections import Counter
from itertools import combinations
from random import Random
from additive_vector import solve,_midpoint,_repair,_split
from verify_additive import truth


def cost(E,W,d):
    return tuple(sum(E[e][2][i] for e in W) for i in range(d))


def main():
    r=Random(85085)
    stats=Counter()
    for n in (4,6,8,10):
        for _ in range(18):
            d=r.choice([2,3])
            E=[(i,j,tuple(r.randrange(2) for k in range(d)))
               for i,j in combinations(range(n),2)
               if (i%2==0 and i+1==j) or r.random()<.27]
            T=truth(n,E)
            for _ in range(4):
                A,B=r.choice(T),r.choice(T)
                M=_midpoint(E,A,B,d)
                assert len(A)-len(M)<=d
                assert all(abs(x+y-2*z)<=3*d for x,y,z in zip(
                    cost(E,A,d),cost(E,B,d),cost(E,M,d)))
                stats['mixtures tested']+=1
            for trial in range(3):
                goal=cost(E,r.choice(T),d) if trial!=1 else tuple(
                    r.randrange(n//2+1) for j in range(d))
                g=int(trial!=2)
                s={}
                W=solve(n,E,goal,g,s)
                stats.update(s)
                stats['targets']+=1
                if W is not None:
                    assert frozenset(W) in T
                    assert max(abs(a-b) for a,b in zip(cost(E,W,d),goal))<=g
                else:
                    assert not any(cost(E,M,d)==goal for M in T)
                    stats['exact NO']+=1
    for d in (2,3,4):
        n=16*d
        E=[(i,(i//16)*16+(i+1)%16,
            tuple(int(i%2 and i//16==j) for j in range(d))) for i in range(n)]
        A=set(range(0,n,2))
        B=set(range(1,n,2))
        M=_midpoint(E,A,B,d)
        assert len(A)-len(M)==d
        T=truth(n,E)
        if d<=3:
            s={}
            assert solve(n,E,(4,)*d,2,s) is None and s["dummy"]>0
            stats.update(s)
            stats['targets']+=1
            stats['exact NO']+=1
        while len(M)<len(A):
            M,_,witness=_repair(E,set(range(n)),list(range(n)),M,stats)
            S,cap=_split(witness)
            assert all(sum((E[e][0] in S)!=(E[e][1] in S) for e in W)<=cap
                       for W in T)
            stats['projected cuts']+=1
    print(dict(stats))


if __name__=='__main__':
    main()
