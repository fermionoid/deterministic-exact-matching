"""Compare Section 49 with enumeration. Needs networkx for the solver."""
from collections import Counter
from itertools import combinations, product
from random import Random
from sys import argv

from blue_clique import spectrum
from verify_general_span import truth


def run(n,k,more,D):
    L = set(range(k))
    E = [(u,v,0) for u,v in combinations(L,2)]+more
    expected = truth(n,E)
    available = set()
    if expected:
        for u,v in combinations(L,2):
            if truth(n-2,remap(n,E,u,v)):
                available.update((u,v))
    try:
        actual = spectrum(n,E,L)
    except ValueError as err:
        assert expected and available!=L and 'exposed' in str(err)
        D['rejected outside promise'] += 1
        return
    assert not expected or available==L
    assert set(actual)==expected,(n,k,more,actual,expected)
    D['within promise'] += 1
    D['witnesses'] += len(actual)
    if expected:
        high = max(expected)
        other = [x for x in expected if (high-x)%2]
        if other:
            assert high-max(other)<=5
            D['gap '+str(high-max(other))] += 1
    return set(actual)


def remap(n,E,u,v):
    ids = {x:j for j,x in enumerate(i for i in range(n) if i not in (u,v))}
    return [(ids[x],ids[y],w) for x,y,w in E if x in ids and y in ids]


def main():
    D = Counter()
    a = [(4,5,0)]+[(x,4+x,1) for x in range(4)]
    a += [(x,y,0) for x in range(2) for y in (6,7)]
    assert run(8,4,a,D)=={0,1,2,4}
    b = [(4,5,0),(6,7,0),(8,9,1),(0,8,0),(2,9,0)]
    b += [(x,4+x,1) for x in range(4)]
    assert run(10,4,b,D)=={0,1,3,5}
    for k in ([2,4] if '--full' in argv else [2]):
        pairs = list(product(range(k),range(k,k+2)))+[(k,k+1)]
        for colors in product((-1,0,1),repeat=len(pairs)):
            run(k+2,k,[(x,y,t) for (x,y),t in zip(pairs,colors) if t>=0],D)
    rng = Random(49049)
    for n in (4,6,8,10,12):
        for _ in range(140):
            k = rng.randrange(2,n)
            r = rng.randrange(k,n+1)
            more = [(u,v,rng.randrange(2)) for u in range(k) for v in range(k,n)
                    if rng.random()<.45]
            if more and rng.random()<.25:
                i,j,w = rng.choice(more)
                more.append((j,i,1-w))
            more += [(u,v,int(u>=r)) for u,v in combinations(range(k,n),2)
                     if (u>=r)==(v>=r) and rng.random()<.52]
            run(n,k,more,D)
    print(D)


if __name__=='__main__':
    main()
