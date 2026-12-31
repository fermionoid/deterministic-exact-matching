"""Exercise independent fee histograms and their consumption across levels."""
from collections import Counter
from itertools import combinations
from random import Random
from port_factors import reference_peel
from verify_port_peel import chain, oracle


def check(V, E, y, counts):
    got = reference_peel(V, E, y, counts)
    truth = oracle(V, E)
    assert set(got) == V-{y}
    for x, row in got.items():
        assert set(row) == set(truth(V-{x,y}))
        for price, ids in row.items():
            assert sorted(v for i in ids for v in E[i][:2]) == sorted(V-{x,y})
            assert sum(E[i][2] for i in ids) == price
        counts["output prices"] += len(row)
    counts["instances"] += 1


def test():
    counts = Counter()
    rng = Random(20261214)
    for i in range(100):
        V, E = chain(3+i%3, rng, True)
        check(V, E, 0, counts)
    # Bricks glued in a chain or tree at pairs of vertices.
    for i in range(105):
        k = 4+i%4
        links = [(j-1 if i%3 == 1 else rng.randrange(j), j) for j in range(1,k)]
        V = frozenset(range(2*k))
        potentials = [rng.randrange(-10**80,10**80) for _ in V]
        E = [(u, v, rng.randrange(-3,4)+potentials[u]+potentials[v])
             for u, v in combinations(V, 2) if u//2 == v//2 or (u//2,v//2) in links]
        if i%4 == 0:
            E.extend((u, v, c+1) for u,v,c in list(E) if u//2 == v//2)
        check(V, E, len(V)-1, counts)
    # Two-hole spectrum can be exponential in binary input, even for K=0.
    for k in range(4, 8):
        V = frozenset(range(2*k))
        E = [(u,v,(0 if u//2 == v//2 else (1-2*(v%2))*(1 << (v//2))))
             for u,v in combinations(V,2) if v//2-u//2 <= 1]
        T = oracle(V, E)
        assert set(T(V)) == {0} and len(T(V-{0,2*k-2})) == 2**(k-2)
        check(V,E,2*k-2,counts)
    # A central set of r+2 points, r singleton odd components, and three
    # even arms. Every arm can supply both contacts on any pair of ports.
    for i in range(50):
        r = 1+i%3
        P = list(range(r+2))
        V = frozenset(range(2*r+8))
        cells = list(range(r+2,2*r+2))
        arms = list(range(2*r+2, 2*r+8))
        E = [(u,v,rng.randrange(-8,9)) for u in P for v in cells+arms]
        for u,v in zip(arms[::2],arms[1::2]):
            E.append((u,v,1))
            E.append((u,v,2))
        check(V,E,arms[-1],counts)
    assert counts["instances"] == counts["terminal"]
    assert counts["signed edges"] and counts["max equal copies"] >= 2
    print(dict(counts))


if __name__ == "__main__":
    test()
