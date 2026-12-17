"""Finite checks of the change of coordinates, including locked cycles."""
from collections import defaultdict
from random import Random
from itertools import combinations,product
from hidden_cube_test import bits, pm, components


def parity_poly(mon):
    p=set()
    for x in mon:
        y=x
        while True:
            p.symmetric_difference_update((y,))
            if not y:break
            y=(y-1)&x
    return p

def first(p):
    j=min(map(int.bit_count,p))
    d={x:sum(i+1 for i in bits(x)) for x in p if x.bit_count()==j}
    l=max(d.values())
    return {x for x in d if d[x]==l}

def basis(x,C):
    for u in C:
        q=1<<(u.bit_length()-1)
        if x&q:
            x^=u^q
    return x

def check(E,F,C):
    piv=sum(1<<(c.bit_length()-1) for c in C)
    cos=defaultdict(set)
    for x in F:cos[basis(x,C)&~piv].add(x)
    mon=set()
    locked=unlock=0
    for b,A in cos.items():
        x=next(iter(A))
        def alt(u):
            # Matching degree one at all cycle vertices
            return (u&x).bit_count()*2==u.bit_count()
        free=[c for c in C if alt(c)]
        if len(free)!=len(C):locked+=1
        if free:unlock+=1
        def cost(y):return sum(E[i][2] for i in bits(y))
        sols=set()
        for choice in product((0,1),repeat=len(free)):
            y=x^sum(u*t for t,u in zip(choice,free))
            if cost(y)!=cost(x):continue
            sols.add(y)
            mon.add(b|(y&piv))
        assert sols==A
    assert mon=={basis(x,C) for x in F}
    assert {basis(x,C) for x in mon}==set(F)
    assert first(parity_poly(F))==first(parity_poly(mon))
    return int(bool(locked and unlock))

if __name__=='__main__':
    rng=Random(20261215)
    s=lc=graphs=0
    for n in (4,6,8,10,12):
        for rnd in range(170):
            E=[(i,i+1,0) for i in range(0,n,2)]
            E+=[(a,b,0 if rnd%3==0 else rng.randrange(-2,3))
               for a,b in combinations(range(n),2) if rng.random()<3.2/n]
            rng.shuffle(E)
            G=defaultdict(list)
            for x,w in pm(E,n):G[w].append(x)
            graphs+=1
            for A in G.values():
                if len(A)<2:continue
                for _ in range(3):
                    x,y=rng.sample(A,2)
                    C=list(components(E,x^y))
                    lc+=check(E,A,C)
                    s+=1
    print('graphs',graphs,'coordinate choices',s,'both locked and free',lc)
    assert lc>100
