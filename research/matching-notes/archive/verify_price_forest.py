"""Test §§104.1-104.5 against independent subset dynamic programs."""
from collections import Counter
from itertools import combinations,product
from random import Random
from price_forest import kernel,peel,balanced,ordinary
from verify_red_chain import reference
from verify_penalty_core import _score,_covers


def support(F):
    return frozenset().union(*(C.V for C in F))


def verify(n,E,L,rng,stats):
    V = frozenset(range(n))
    ref = reference(n,E)
    exact = ref(V)
    assert exact
    k,rows,tree = kernel(V,E,L)
    top,_ = _score(V,[(i,j,w+2*L) for i,j,w in E])(V)
    assert top-n*L==k>=max(exact)
    assert set(ref(V-rows))=={0}
    assert tree.V==V-rows
    stats['inputs'] += 1
    stats['strict'] += int(max(exact)<k)
    stats['nonempty removed'] += int(bool(rows))
    stats['no removal'] += int(not rows)
    stats['parallel or loops'] += int(len({tuple(sorted([u,v])) for u,v,c in E if u!=v})<len(E))
    edges = [(u,v,c) for i,j,c in E if i!=j for u,v in ((i,j),(j,i))]
    blue = {(u,v) for u,v,c in edges if not c}

    def branch(C):
        assert len(C.V)%2
        for v in C.V:
            costs = ref(C.V-{v})
            assert costs
            if v in C.ports:
                assert set(costs)=={0}
            else:
                assert max(costs)>0
            stats['near spectra'] += 1
        if C.kids:
            stats['positive length branches'] += 1
            stats['maximum length'] = max(stats['maximum length'],C.z)
            for D in C.kids:
                branch(D)

    def block(B,even):
        O,T,Z = B.O,B.T,B.Z
        A = support(T)
        R = support(Z)
        assert not (A&R or A&O or R&O)
        assert len(O)-len(T)==int(not even)
        for D in T:
            for u,v,c in edges:
                if u in D.V and v in (O|A|R)-D.V:
                    assert v in O and not c and u in D.ports
            stats['nontrivial odd groups'] += int(len(D.V)>1)
            stats['paid group interiors'] += int(any(c and i in D.V and j in D.V for i,j,c in E))
        if even:
            assert _covers([D.V for D in T],O,blue)
        else:
            for v in O:
                assert _covers([D.V for D in T],O-{v},blue)
        assert set(ref(R))=={0}
        stats['ordinary blocks'] += int(not even)
        stats['nonempty remainders'] += int(bool(R))
        stats['paid remainders'] += int(any(c and i in R and j in R for i,j,c in E))
        if T:
            forest(T)
        if Z:
            neutral(Z)

    def forest(F):
        bs = ordinary(F)
        U = support(F)
        assert frozenset().union(*(D.ports for D in F))==frozenset().union(*(B.O for B in bs))
        for B in bs:
            X = B.O|support(B.T)|support(B.Z)
            for u,v,c in edges:
                if u in X and v in U-X:
                    assert not c and u in B.O
            block(B,False)

    def neutral(F):
        assert set(ref(support(F)))=={0}
        B = balanced(F)
        if B is None:
            forest(F)
        else:
            stats['balanced rounds'] += 1
            stats['rise'] += int(max((C.h for C in B.Z),default=0)>max(C.h for C in F))
            block(B,True)

    for tr in (tree,peel(tree.V,E,L,order=rng.sample(sorted(tree.V),len(tree.V)))):
        for D in tr.roots:
            branch(D)
        neutral(tr.roots)
    # Check the general contraction-free tree on the original graph.
    tr = peel(V,E,(max((c for u,v,c in E),default=0)+1)*(n+1),remove_complement=True)
    assert tr.k==max(exact)
    for F in tr.Z:
        assert 3<=len(F)<=n-3
        for v in F:
            assert ref(F-{v})
            stats['general FC'] += 1


def main():
    rng = Random(104105)
    stats = Counter()
    for n in [0,2,4]:
        ee = list(combinations(range(n),2))
        for w in product((-1,0,1),repeat=len(ee)):
            E = [(*e,c) for e,c in zip(ee,w) if c>=0]
            if reference(n,E)(frozenset(range(n))):
                verify(n,E,1,rng,stats)
    for n in [6,8,10,12,14,16]:
        for t in range(90):
            L = rng.randrange(1,9)
            E = [(v,v+1,0) for v in range(0,n,2)]
            if t%3==0:
                # Edges to a vertex whose mate is forced by preceding pairs.
                E += [(i,j,rng.randrange(2*L+1)) for i in range(1,n,2)
                      for j in range(i+1,n) if not rng.randrange(4)]
            else:
                E += [(u,v,rng.randrange(6) if not rng.randrange(3) else 0)
                      for u,v in combinations(range(n),2) if not rng.randrange(5)]
            if t%4==0:
                E += [(1,0,0),(0,0,L)]
            verify(n,E,L,rng,stats)
    # Free singleton exits, possible paid multiple exits inside deep odd parts.
    for t in range(210):
        n = rng.choice((8,10,12,14,16))
        E = [(v,v+1,0) for v in range(0,n,2)]
        for j in range(1,n-1,2):
            E.append((j,j+1,rng.randrange(5)))
            E.append((j,j+2,rng.randrange(5)))
        rng.shuffle(E)
        verify(n,E,rng.randrange(1,10),rng,stats)
    print(stats)


if __name__=='__main__':
    main()
