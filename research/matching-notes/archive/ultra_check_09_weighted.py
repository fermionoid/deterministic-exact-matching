"""Signed, normalized, parallel and large-integer instances of the all-label check."""
from itertools import product,combinations
from collections import Counter
from random import Random
from ultra_check_09_ties import check,ordinary


def normalized(n,E):
    h=ordinary(n,E)
    assert h is not None
    new=[(a,b,c+h[a]+h[b]) for a,b,c in E]
    assert ordinary(n,new)==[sum(h)]*n
    return new


def all5():
    stats=Counter()
    pairs=list(combinations(range(5),2))
    for weights in product((None,-1,1),repeat=10):
        E=[(a,b,c) for (a,b),c in zip(pairs,weights) if c is not None]
        h=ordinary(5,E)
        if h is not None and len(set(h))==1:
            check(5,E,stats)
    print('5 vertices all signed simple',dict(stats),flush=True)


def more():
    rng=Random(91039)
    stats=Counter()
    for j in range(90):
        n=(5,7,9)[j%3]
        # The base odd cycle ensures every hole is possible.
        pairs=[(i,(i+1)%n) for i in range(n)]
        pairs+=[rng.choice(list(combinations(range(n),2))) for _ in range(1+j%5)]
        w=[rng.choice([-3,-2,0,0,1,2,2,7]) if j%7 else 0 for _ in pairs]
        if j%13==0:
            w[0]=-(1<<513)
            w[-1]=(1<<513)+1
        E=normalized(n,[(a,b,c) for (a,b),c in zip(pairs,w)])
        check(n,E,stats)
    # C=012, D=3456, exits 03 and 14. Each residual PM has a two-way
    # tie between the two edges 56. Every original hole is possible.
    E=[(0,1,0),(1,2,0),(2,0,0),(3,4,0),(5,6,0),(5,6,0),
       (0,3,0),(1,4,0),(0,5,0),(1,6,0)]
    assert ordinary(7,E)==[0]*7
    check(7,E,stats)
    print('normalized, ties and long weights',dict(stats),flush=True)


if __name__=='__main__':
    more()
    all5()
