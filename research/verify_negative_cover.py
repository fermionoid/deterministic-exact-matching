"""Internal verification of the negative-cycle bounds and weighted stretch."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb
from random import Random

from negative_cover import (least_mass, localized, ring, ring_board, solve, stretch)
from span_flow import assignment


def cycles(n, arcs):
    """Enumerate vertex-simple cycles independently by a minimum-vertex root."""
    adj = [[] for _ in range(n)]
    for u,v,c in arcs:
        adj[u].append((v,c))
    def visit(start, u, seen, cost):
        for v,c in adj[u]:
            if v == start:
                if cost+c < 0:
                    yield frozenset(seen), cost+c
            elif v>start and v not in seen:
                yield from visit(start, v, seen | {v}, cost+c)
    for i in range(n):
        yield from visit(i, i, {i}, 0)


def optimum(n, sets):
    for j in range(n+1):
        for vs in combinations(range(n),j):
            if all(not C.isdisjoint(vs) for C in sets):
                return j
    raise ArithmeticError('empty cycle')


def exercise(n, es, weights):
    items = list(cycles(n, es))
    best = least_mass(n, es, weights)
    if items:
        assert best and (best[0],len(best[1])) == min(
            (sum(weights[i] for i in C),len(C)) for C,g in items)
    else:
        assert best is None
    out = solve(n, es)
    sets = [C for C,g in items]
    opt = optimum(n, sets)
    assert opt <= len(out['vertices']) <= out['cap']
    assert all(not C.isdisjoint(out['vertices']) for C in sets)
    assert Fraction(out['mass']) <= 3*opt
    if items:
        x = [w+1 for w in weights]
        d = min(sum(x[v] for v in C) for C in sets)
        owners, e, q = stretch(n, es, x, d)
        assert len(owners) <= 2*n
        grown = list(cycles(len(owners), e))
        assert all(len(C) >= q for C,g in grown)
        assert Counter((frozenset(owners[i] for i in C),g) for C,g in grown) == Counter(items)
        actual = solve(n, es, (x,d))
        assert all(not C.isdisjoint(actual['vertices']) for C in sets)
    return Counter(graphs=1, cyclic=int(bool(items)), negatives=len(items), optimal=int(len(out['vertices'])==opt))


def all3(start,count):
    stats = Counter()
    pairs = [(i,j) for i,j in product(range(3),repeat=2) if i!=j]
    for i in range(start,start+count):
        arcs = [(u,v,(i//(4**j))%4-2) for j,(u,v) in enumerate(pairs) if i//(4**j)%4]
        stats.update(exercise(3,arcs,[i%3,0,i%7]))
    return dict(stats)


def randoms(seed,count):
    stats = Counter()
    rng = Random(seed)
    for i in range(count):
        n = i%7+1
        arcs = [(u,v,rng.choice([-1,0,1])) for u,v in product(range(n),repeat=2)
                if rng.random()<.33]
        if i%2 and arcs:arcs.append(rng.choice(arcs))
        stats.update(exercise(n,arcs,[rng.randrange(7) for v in range(n)]))
    return dict(stats)


def ring_test(k):
    n, arcs = ring(k)
    m, es = ring_board(k)
    s=(k+1)//2
    assert m==n and all(b in (0,1) for i,j,b in es)
    assert [(i,j,b-es[i][2]) for i,j,b in es[n:]]==arcs
    assert sum(b for u,v,b in es[:n])==k
    mass=[int(i%(k+s)==0) for i in range(n)]
    covered=least_mass(n,arcs,mass)
    girth=least_mass(n,arcs,[1]*n)
    assert covered[0]==s and girth[0]==k+(k-1)*s
    def gap(pins):
        opts=es[:n]+[e for e in es[n:] if e[0] not in pins]
        return k-assignment(n,opts).value
    samples=0
    for j in range(s+1):
        assert gap({i*(k+s) for i in range(j)})==max(k-2*j,0)
    if k<=5:
        # Enumerate the negative cycles via an independent DFS.
        items=list(cycles(n,arcs))
        assert len(items)==sum(comb(k,i)*s**(k-i) for i in range(s,k+1))
        assert all(A&B for (A,g),(B,h) in combinations(items,2))
        assert min(len(A) for A,g in items)==girth[0]
        assert optimum(n,[A for A,g in items])==s
        for j in range(s+1):
            if k>3 and j>1:break
            for pins in combinations(range(n),j):
                assert gap(set(pins))==max([0]+[-g for A,g in items if A.isdisjoint(pins)])
                samples+=1
    return dict(k=k,n=n,girth=girth[0],fractional=str(Fraction(k,s)),pins=s,samples=samples)


def ball(n):
    """A diameter split is needed on a directed cycle longer than the threshold."""
    arcs = [(i,(i+1)%n,-1) for i in range(n)]
    scale=2*(2*n-1).bit_length()
    cut,mass,cap=localized(n,arcs,n,scale)
    assert cut and not mass and len(cut)+len(mass)<=cap<n
    return dict(n=n,cuts=len(cut),dual=len(mass),cap=cap)


def run(kind,x=0,y=0):
    if kind=='all':return all3(x,y)
    if kind=='random':return randoms(x,y)
    if kind=='ring':return ring_test(x)
    if kind=='ball':return ball(x)
    raise ValueError(kind)


if __name__=='__main__':
    import json,sys
    print(json.dumps(run(sys.argv[1],*map(int,sys.argv[2:]))))
