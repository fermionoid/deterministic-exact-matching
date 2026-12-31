"""Direct edge-number checks on claimed examples. No gauge or symmetry reductions."""
from itertools import combinations
from functools import lru_cache

example=[(0,9),(0,11),(1,6),(1,13),(2,7),(2,8),(3,10),(3,12),(4,11),(5,7),(6,13),(7,8),(9,11),(10,12)]
def allpm(m,E):
    @lru_cache(None)
    def rec(U):
        if not U:return (frozenset(),)
        i=min(U)
        return tuple(z|{e} for e,(a,b) in enumerate(E) if i in (a,b) and a in U and b in U
                     for z in rec(U-{a,b}))
    return rec(frozenset(range(2*m)))


def pins(G,bad,t):
    return [z for z in combinations(sorted(G),t) if not any(N.issuperset(z) for N in bad)]


def check(m,k,edges,red):
    E=[(2*i,2*i+1) for i in range(m)]+edges
    assert len(E)==len({tuple(sorted(x)) for x in E})
    A=allpm(m,E)
    M=set(range(m))
    F=set(range(k))
    bad=[x for x in A if not F<=x]
    good=[x for x in A if len(red&x)%2==0]
    assert M in good and all(F<=x for x in good)
    print('PM, outside, even',len(A),len(bad),len(good))
    for i,x in enumerate(A):print(i,len(red&x)%2,sorted(x))
    for x in good:
        print('pins',sorted(x),[(j,len(pins(x,bad,j))) for j in range(1,4)])
        print(pins(x,bad,2))
    print('covered edges',len(set().union(*A)),len(E))
    assert not pins(M,bad,2)
    return A,good,bad


if __name__=='__main__':
    A,good,bad=check(7,3,example,{8,9,11,12,15})
    assert len(good)==2 and len(bad)==8
    assert not pins(good[1],bad,1) and (0,18) in pins(good[1],bad,2)
    assert A[2]^A[4]^A[5]^A[6]==A[0]^A[1]
    assert set().union(*A)==set(range(21))


both=[(0,9),(0,11),(1,5),(1,6),(2,6),(2,7),(2,8),(3,10),(3,11),(3,12),(4,12),(4,13),(5,8),
      (6,13),(7,8),(9,11),(10,12)]
redB={7,8,12,14,19}


def coverage_table(P,g,bad):
    Q=sorted(g)
    return [[next(i for i,x in enumerate(P) if x in bad and u in x and v in x)
             for v in Q[j+1:]] for j,u in enumerate(Q[:-1])]


if __name__=='__main__':
    P,good,bad=check(7,3,both,redB)
    assert len(good)==2 and len(bad)==17
    assert set().union(*P)==set(range(24))
    for g in good:
        assert not pins(g,bad,2) and set(range(3))<=g
        print('base',sorted(g),'coverage rows',coverage_table(P,g,bad))
    assert all(any(pins(g,[x for x in bad if e not in x],2) for g in good if e not in g) for e in range(7,24))
    # Independent cross-check by all subsets of the edge list of size 7.
    E=[(2*i,2*i+1) for i in range(7)]+both
    direct={frozenset(T) for T in combinations(range(24),7) if len({v for e in T for v in E[e]})==14}
    assert set(P)==direct
    print('all 346104 subsets cross-checked')
