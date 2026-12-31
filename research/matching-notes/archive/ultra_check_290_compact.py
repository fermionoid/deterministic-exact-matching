"""Finite coefficient-algebra cross-check for directed_compact, no project imports."""
from itertools import combinations
from collections import Counter

P, M = 17, 8
R = range(M)
D = 1 << M


def det(a):
    w = [row[:] for row in a]
    acc = 1
    for j in range(len(w)):
        i = next((i for i in range(j, len(w)) if w[i][j] % P), None)
        if i is None:
            return 0
        if i != j:
            w[i], w[j] = w[j], w[i]
            acc = -acc
        acc = acc*w[j][j] % P
        inv = pow(w[j][j], -1, P)
        for i in range(j+1,len(w)):
            t = w[i][j]*inv % P
            if t:
                for k in range(j+1,len(w)):
                    w[i][k] = (w[i][k] - t*w[j][k]) % P
    return acc


def walsh(a):
    b = a[:]
    size = 1
    while size < len(b):
        for i in range(0,len(b),2*size):
            for j in range(i,i+size):
                x,y = b[j],b[j+size]
                b[j], b[j+size] = (x+y)%P,(x-y)%P
        size *= 2
    return b


def rank_xor(gens):
    # Multiplication in the basis of D_i^2=1 translates support by XOR.
    basis = {}
    for g in gens:
        for z in range(D):
            w = [g[i ^ z] for i in range(D)]
            for i in range(D):
                t = w[i]
                if not t:
                    continue
                if i not in basis:
                    a = pow(t,-1,P)
                    basis[i] = [(x*a)%P for x in w]
                    break
                w = [(x-t*y)%P for x,y in zip(w,basis[i])]
    return len(basis)


def verify(name, x, y, witness, expected):
    # All minors of order 7 at all 256 choices of the square roots.
    samples = {(i,j):[] for i in R for j in R}
    for mask in range(D):
        d = [(-1)**(mask >> i & 1) for i in R]
        mat = [[(x[i][j]*d[j]-d[i]*y[i][j])%P for j in R] for i in R]
        for i,j in samples:
            samples[i,j].append(det([[mat[u][v] for v in R if v!=j]
                                     for u in R if u!=i]))
    # Exact evaluation-space upper bound, coefficient-space lower bound.
    common = sum(not any(f[j] for f in samples.values()) for j in range(D))
    assert all(0 in f for f in samples.values())
    gs = []
    for item in witness:
        coeffs = [(z*pow(D,-1,P))%P for z in walsh(samples[item])]
        assert walsh(coeffs) == samples[item]
        gs.append(coeffs)
    lower = rank_xor(gs)
    assert lower == D-common == expected
    print(name, 'ideal rank', lower, 'common roots',common,
          'individual nonzero counts',dict(Counter(sum(bool(x) for x in f)
                                                 for f in samples.values())))


if __name__ == "__main__":
    a = [[pow(i+j+1,-1,P) for j in R] for i in R]
    count = Counter()
    for j in range(1,M//2+1):
        for X in combinations(R,j):
            for Y in combinations([i for i in R if i not in X],j):
                assert det([[a[u][v] for v in Y] for u in X])
                count[j] += 1
                if j == 2:
                    b,c,e,f = [a[u][v] for u in X for v in Y]
                    assert (c*e*f+b*c*e-b*e*f-b*c*f) % P == 0
    print('Cauchy disjoint rectangles',dict(count))
    verify('equal',a,a,[(0,j) for j in range(1,5)],70)
    x = [[int(i==j and i<6) for j in R] for i in R]
    y = [[0]*M for _ in R]
    x[6][7] = x[7][6] = y[6][7] = 1
    y[7][6] = -1
    verify('inconsistent',x,y,[(6,7),(7,6)],256)
