"""Compare Section 90 with expanded minors and a long Fibonacci recurrence."""
from collections import Counter
from itertools import combinations
from random import Random
from exposure import Shore
from exposure_frontier import Frontier,table
from exposure_network import network
from exposure_wedge import _cramer, _wedge, _exterior, reduce_system, wedge_table


def chain(t):
    # v_i=t-i, v_0=t, v_{-1}=t+1. Each row sees v_i,v_{i-1},v_{i-2}.
    E = [(t+3+i,t-i+h) for i in range(1,t+1) for h in range(3)]
    C = [(i,i+1,1) for i in range(0,t+4,2)]
    return Shore(2*t+4,E,range(t+4)),C


def main():
    rng = Random(931751)
    stats = Counter()
    for d in (2,3):
        for _ in range(85):
            n = d+rng.randrange(1,4)
            sources = tuple(range(d))
            rules = {i:tuple(j for j in range(n) if j!=i and rng.random()<.5)
                     for i in range(d,n)}
            free,small = reduce_system(sources,rules)
            for f,r in ((set(),rules),(free,small)):
                V = list(range(n))
                rng.shuffle(V)
                F = Frontier(sources,f,r,V)
                L = [_cramer(sources,f,r,v)[0] for v in range(n)]
                pairs = list(combinations(range(n),2))
                for j in range(1,min(2,d*(d-1)//2)+1):
                    subset = rng.sample(pairs,j)
                    expected = bool(_exterior([_wedge(L[x],L[y]) for x,y in subset]))
                    assert F.independent(subset) == expected,(sources,f,r,subset)
                    stats['decisions'] += 1
                    stats['dependent'] += not expected
    print(stats)
    for t in (4,8,12,64,160):
        S,C = chain(t)
        Q,R = network(S)
        f,r = reduce_system(Q,R)
        assert S.d==4 and not f and len(r)==t
        F = Frontier(Q,f,r)
        assert F.width==2
        assert F.independent([(0,1)])
        assert not F.independent([(0,1),(2,3)])
        if t<=12:
            row,h = _cramer(Q,f,r,0)
            assert h==t
            a,b = 1,1
            for _ in range(t):
                a,b = b,a+b
            assert sum(map(len,row))==b
            print('t',t,'terms',b)
        else:
            print('t',t,'width',F.width)
    for _ in range(100):
        n = rng.choice((3,4,5))
        E = [e for e in combinations(range(n),2) if rng.randrange(2)]
        C = [(i,j,k//2) for k,(i,j) in enumerate(combinations(range(3),2))]
        S = Shore(n,E,range(3))
        assert table(S,C)==wedge_table(S,C)
    print('100 tables agree')


if __name__=='__main__':
    main()
