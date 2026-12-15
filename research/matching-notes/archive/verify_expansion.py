"""Check the adaptive solver against independent bipartite PM enumeration."""
from collections import Counter
from itertools import product
from random import Random
from sys import argv
from expansion import _bridge,_chain,_optimal,_supply_cut
from expansion import cost,endpoint,prune,reserve,solve


def values(n,E,neighborhood=None):
    adj = [[] for _ in range(n)]
    for e,(u,v,w) in enumerate(E):
        adj[u].append((v,w,e))
    result = set()
    def visit(i,S,w,M):
        if i==n:
            if neighborhood is None or any(len(set(M)-set(Q))<=2 for Q in neighborhood):
                result.add(w)
            return
        for v,a,e in adj[i]:
            if v not in S:
                visit(i+1,S|{v},w+a,M+(e,))
    visit(0,set(),0,())
    return result


def verify(n,E,M,r):
    assert sorted(E[e][0] for e in M)==list(range(n))
    assert sorted(E[e][1] for e in M)==list(range(n))
    assert cost(E,M)==r


def check(n,E,stats,extra=False):
    V = values(n,E)
    for r in range(-1,n+2):
        st = {}
        M = solve(n,E,r,stats=st)
        assert (M is not None)==(r in V),(n,E,r,M,V,st)
        if M is not None:
            verify(n,E,M,r)
            stats['witnesses'] += 1
        stats[st['method']] += 1
        stats['targets'] += 1
    stats['inputs'] += 1
    if not extra or not V:
        return
    X = _optimal(n,E)
    for d in range(min(3,max(V)-min(V))+1):
        rho,run = endpoint(n,E,X,d)
        if rho<=6:
            M = run()
            assert (M is not None)==(d+min(V) in V)
            if M is not None:
                verify(n,E,M,d+min(V))
            stats['direct endpoint'] += 1
    for R in (1,2,4):
        items = reserve(n,E,X,[],R)
        rows = []
        for h,C in items:
            M = list(X)
            for e in C:
                rows.append(E[e][0])
                M[E[e][0]] = e
            assert len(C)<=R and 1<=h<=R
            verify(n,E,M,min(V)+h)
        assert len(set(rows))==len(rows)
        stats['cycles'] += len(items)
    chain = list(_chain(n,E,X))
    for M in chain:
        assert cost(E,M) in V
        verify(n,E,M,cost(E,M))
    assert cost(E,chain[0])==min(V) and cost(E,chain[-1])==max(V)
    stats['chains'] += 1
    if n<=7:
        owner = {E[e][1]:i for i,e in enumerate(X)}
        H = [(u,owner[v],w) for u,v,w in E]
        near = values(n,E,list(_chain(n,H,X)))
        for r in range(min(V),max(V)+1):
            st = {}
            M = _bridge(n,E,X,r,X,[],2,3,st)
            assert (M is not None)==(r in near),(E,X,r,near,M,st)
            if M is not None:
                verify(n,E,M,r)
                stats['forced '+st['method']] += 1


def cuts(rng,stats):
    for n in range(2,9):
        for _ in range(50):
            D = [(u,v) for u in range(n) for v in range(n) if rng.randrange(5)<2]
            a = rng.randrange(1,6)
            U = {i for i in range(n) if rng.randrange(3)}
            def bad(S,U,D):
                return (a*sum(u in S and v not in U for u,v in D)-len(S)
                        -a*a*sum(u in S and v in U-S for u,v in D))
            def worst(U,D):
                return max(bad({x for x,y in zip(sorted(U),seq) if y},U,D)
                           for seq in product((0,1),repeat=len(U)))
            S = _supply_cut(n,D,U,a)
            assert S<=U and bad(S,U,D)==worst(U,D)
            T = prune(n,D,set(range(n))-U,a)
            assert T<=U and worst(T,D)==worst(T,[(y,x) for x,y in D])==0
            stats['cuts'] += 1


def main():
    stats = Counter()
    rng = Random(610061)
    full = '--full' in argv
    for n in range(4 if full else 3):
        for v in product((-1,0,1),repeat=n*n):
            check(n,[(i//n,i%n,w) for i,w in enumerate(v) if w>=0],stats,n<=2)
    for n in range(2,9):
        for j in range(55 if full else 7):
            E = []
            for a in range(3):
                cols = list(range(n))
                rng.shuffle(cols)
                E.extend((u,v,rng.randrange(2) if j%2 else int(a>0)) for u,v in enumerate(cols))
            rng.shuffle(E)
            check(n,E,stats,j<10)
    cuts(rng,stats)
    print(stats)


if __name__=='__main__':
    main()
