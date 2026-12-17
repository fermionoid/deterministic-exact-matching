"""Independent checks for Ultra 247. Python stdlib only."""
from itertools import product, combinations
from fractions import Fraction as F
from math import ceil
from functools import reduce
from operator import mul


def times(xs):
    return reduce(mul, xs, 1)


def run(s, steps, tail, priority=False, balance=False):
    I = set(range(-s, s + 1))
    A = {0}
    remaining = steps + tail
    for a in steps:
        R = A & I
        assert min(remaining) < 0 < max(remaining)
        good = {v for v in remaining if ({t+v for t in R} & I) - R}
        assert a in good
        if priority:
            pref = -1 if balance and sum(steps+tail)-sum(remaining)>0 else 1
            assert a == max(good, key=lambda v: (abs(v), pref*v))
        A |= {t+a for t in A}
        remaining.remove(a)
    R = A & I
    assert sorted(remaining) == sorted(tail)
    if R != I and min(tail) < 0 < max(tail):
        d = next(d for d in range(1, s+1)
                 if all((v in R) == (v+d in R) for v in range(-s, s-d+1)))
        assert all(v % d == 0 for v in tail)
        assert all(not (({v+b for v in R} & I) - R) for b in tail)
    else:
        d = None
    full = A.copy()
    for a in tail:
        full |= {v+a for v in full}
    print('window', s, 'd', d, 'omitted', sorted(I-R),
          'recoverable', sorted((full & I) - R), 'total length', sum(map(abs, steps+tail)))
    return d, I-R, (full & I)-R


def windows():
    assert run(9, [-9, -5, 2, 6, 6], [8, -8]) == (8, {-4, 4}, {-4, 4})
    steps = [14, -14, -13, 9, 8, 8, 8, 8, 8, -8]
    tail = [8, -8]
    assert run(14, steps, tail, True) == (8, {-9, -1, 7}, {7})
    big = [8]*2+[-8]*6
    assert run(14, steps, big, True) == (8, {-9,-1,7}, {-9,-1,7})
    balanced = [14, -14, 13, -9, -8, 8, -8, -8, -8, -8]
    assert run(14, balanced, [-v for v in big], True, True) == (8, {-7,1,9}, {-7,1,9})
    good = [14,-14,-13,9,8,-8,-8,8,8,8,8,-8,-8]
    good_tail = [8,8,-8,-8,-8]
    assert sorted(good+good_tail) == sorted(steps+big)
    assert run(14,good,good_tail) == (None,set(),set())
    other = [-14, -13, -8, 8, 8, 8, 8, 8, 9, -8]
    assert sorted(steps+tail) == sorted(other+[14, 8])
    assert run(14, other, [14, 8])[0] is None


def matmul(P, Q):
    return [[sum(a*b for a, b in zip(row, col)) for col in zip(*Q)]
            for row in P]


def bridges():
    # f[0,1] is split over parallel edges. Both loops here are genuine.
    f = [(0, 0, F(2, 12)), (0, 1, F(1, 12)), (0, 1, F(2, 12)),
         (1, 0, F(3, 12)), (1, 1, F(6, 12))]
    b = [sum(v for i, j, v in f if i == u) for u in range(2)]
    W = sum(b)
    pi = [v/W for v in b]
    P = [[sum(x for i, j, x in f if (i,j) == (u,v))/b[u] for v in range(2)]
         for u in range(2)]
    for L, delta in [(1,F(1,3)), (1,F(9,20)), (2,F(3,5)), (2,F(2,3)), (2,F(4,5)), (1,F(7,10))]:
        T = P if L == 1 else matmul(P, P)
        assert min(T[i][j]/pi[j] for i,j in product(range(2),repeat=2)) >= delta
        k = ceil(2/delta)
        q = F(2,k)
        Q = [[(T[i][j]-q*pi[j])/(1-q) for j in range(2)] for i in range(2)]
        paths = {(i,j): [] for i,j in product(range(2), repeat=2)}
        for ids in product(range(len(f)), repeat=L):
            walk = [f[z] for z in ids]
            if any(e[1]!=g[0] for e,g in zip(walk,walk[1:])):
                continue
            i,j = walk[0][0],walk[-1][1]
            paths[i,j].append((ids,times(x/b[u] for u,v,x in walk)/T[i][j]))
        for gap in range(1,k):
            total = F(0)
            count = [[F(0)]*len(f) for _ in range(k*L)]
            for j in range(k):
                resets = {j,(j+gap)%k}
                for ends in product(range(2),repeat=k):
                    moves = list(zip(ends, ends[1:]+ends[:1]))
                    mass = times(pi[v] if h in resets else Q[u][v]
                                 for h,(u,v) in enumerate(moves))/k
                    total += mass
                    for h,pair in enumerate(moves):
                        for ids, weight in paths[pair]:
                            for t, edge in enumerate(ids):
                                count[h*L+t][edge] += mass*weight
            assert total == 1
            assert all(row == [v/W for _,_,v in f] for row in count)
        print('bridges L,delta,k', L,delta,k)


def sign(seq):
    return (-1)**sum(a>b for i,a in enumerate(seq) for b in seq[i+1:])


def wedge(left, right):
    out = {}
    for I, x in left.items():
        for J, y in right.items():
            if set(I).isdisjoint(J):
                key = tuple(sorted(I+J))
                out[key] = out.get(key, 0) + x*y*sign(I+J)
    return {k:x for k,x in out.items() if x}


def exterior():
    s = 4
    tags = range(1,7)
    D = {i:{(a,s+b): i**(a+b) for a,b in product(range(s),repeat=2)} for i in tags}
    tested = 0
    for l in range(1,s+1):
        I = tuple(range(l))+tuple(range(s,s+l))
        for seq in product(tags, repeat=l):
            prod = reduce(wedge, (D[i] for i in seq), {(): 1})
            assert bool(prod) == (len(set(seq)) == l)
            assert prod.get(I,0) == (-1)**(l*(l-1)//2)*times(
                (u-v)**2 for u,v in combinations(seq,2))
            tested += 1
    print('exterior tuples',tested)


if __name__ == '__main__':
    windows()
    bridges()
    exterior()
