"""Independent checks for directed_rank. No imports from the reviewed project."""
from collections import Counter
from itertools import combinations
from math import comb
from random import Random


def bits(a):
    while a:
        b = a & -a
        yield b
        a ^= b


def term_rank(rows):
    # Maximum monomial size in a subdeterminant with independent entries.
    possible = {0}
    for edges in rows:
        possible |= {used | t for used in possible for t in bits(edges & ~used)}
    return max(x.bit_count() for x in possible)


def all_cuts():
    nt, nu = 2, 3
    n = nt+nu
    T, U = (1 << nt)-1, ((1 << nu)-1) << nt
    arcs = [(u,v) for u in range(n) for v in range(nt,n) if u != v]
    cuts = sorted(range(1 << n),key=int.bit_count)
    def removed(ad, cut):
        live = T & ~cut
        while True:
            reached = live
            for v in bits(live):
                reached |= ad[v.bit_length()-1] & ~cut
            if reached == live:
                return reached & U
            live = reached

    count = Counter()
    for mask in range(1 << len(arcs)):
        ad = [0]*n
        for h,(i,j) in enumerate(arcs):
            if mask >> h & 1:
                ad[i] |= 1 << j
        survive = [removed(ad, c) for c in cuts]
        for J in range(1 << nu):
            targets = J << nt
            optimum = next(c.bit_count() for c,live in zip(cuts,survive)
                           if not live & targets)
            # U columns retain their bit indices. Private sinks use fresh bits.
            rows = [a | (U & (1 << i)) | ((targets & (1 << i)) << n)
                    for i,a in enumerate(ad)]
            z = term_rank(rows) - nu
            assert z == optimum, (mask,J,z,optimum)
            count[z] += 1
    print("cuts",dict(count))


def rank(vecs,p):
    piv = {}
    for vec in vecs:
        v = list(vec)
        for j in range(len(v)):
            x = v[j] % p
            if x:
                if j not in piv:
                    piv[j] = [(a*pow(x,-1,p))%p for a in v]
                    break
                v = [(a-x*b)%p for a,b in zip(v,piv[j])]
    return len(piv)


def tv(a):
    return list(map(list,zip(*a)))


def plus(a,b):
    return [u+v for u,v in zip(a,b)]


def projection_checks():
    # Test the local linear algebra with L_test=2 or 3, not the much
    # larger global threshold from the theorem.
    rng = Random(289)
    counts = Counter()
    for p in (3,5,19):
        for L in (2,3):
            m = 8*L
            unit = [[int(i == j) for j in range(m)] for i in range(m)]
            for rep in range(4):
                w = [[rng.randrange(p) for _ in range(m)] for _ in range(m)]
                X = [list(v) for v in zip(unit,tv(w))]
                Y = [list(v) for v in zip(unit,w)]
                def combine(side, ids):
                    x = [0]*m
                    for j in ids:
                        x = plus(x,side[j][j%2])
                    return x
                # One dependence for each side, on disjoint L-element sets.
                C = [combine(X,range(L))]
                D = [combine(Y,range(L,2*L))]
                retired = set()
                steps = 0
                def group(side,I):
                    return [x for j in I for x in side[j]]
                while True:
                    left = sorted(set(range(m))-retired)
                    found = False
                    for size in range(1,L+1):
                        for I in combinations(left,size):
                            xx,yy = group(X,I),group(Y,I)
                            if (rank(C+xx,p)<rank(C,p)+2*size or
                                rank(D+yy,p)<rank(D,p)+2*size):
                                found = True
                                break
                        if found:
                            break
                    if not found:
                        break
                    # Skip accidental specialization failures of the original
                    # joint independence assumption along this sequence.
                    union = retired.union(I)
                    if any(rank(group(s,union),p) != 2*len(union) for s in (X,Y)):
                        break
                    retired.update(I)
                    C += xx
                    D += yy
                    steps += 1
                    assert steps <= 2
                if found:
                    counts["excluded_specializations"] += 1
                    continue
                counts['batches'] += 1
                counts['tight_retirements'] += len(retired) == 2*L
                # Rank of a doubly projected map via the bordered matrix
                # [[commutator, C],[D,0]] minus the ranks of C and D.
                for J in [(),(0,), (m-1,), tuple(range(m-L+1,m)), (0,m-1)]:
                    h = [rng.randrange(1,p) if i in J else 0 for i in range(m)]
                    comm = [[(h[i]-h[j])*w[i][j] for j in range(m)] for i in range(m)]
                    border = [row+b for row,b in zip(comm,tv(C))]
                    border += [row+[0]*len(C) for row in D]
                    measured = rank(border,p)-rank(C,p)-rank(D,p)
                    assert measured == 2*len(set(J)-retired)
                    counts['projected_ranks'] += 1
    print("local projection",dict(counts))


def threshold():
    for r in range(1,5):
        L = 2
        while True:
            a = 2*L*(2*r+3)
            if (1 << (L*L)) > comb(2*L*L+a,a):
                break
            L += 1
        print("r,L,min m,budget",r,L,2*(2*r+1)*L,2*r+10*r*L)


if __name__ == '__main__':
    threshold()
    all_cuts()
    projection_checks()
