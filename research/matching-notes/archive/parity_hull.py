"""Exact real affine hull of bipartite perfect matchings of one parity.

The certified mod 4 and exact-budget tests may return 'undecided'.
n is the size of each shore, edges are (left,right,integer label).
All witnesses use indices in the input list; no third-party libraries.
"""
from dataclasses import dataclass
from fractions import Fraction

from one_hit import Result
from threshold_lattice import first_outside


def _price(edges,M):
    return sum(edges[i][2] for i in M)


def _opt(n,edges,parity,prices):
    # Opposite to the forbidden parity. first_outside uses simultaneous
    # integer-affine generators at all objective thresholds.
    weighted = [(u,v,p) for (u,v,_),p in zip(edges,prices)]
    out = first_outside(n,weighted,[w for u,v,w in edges],1-parity,2)
    return None if out is None else out[1]


def _primitive(x):
    from math import gcd
    d = gcd(*x)
    return tuple(v//d for v in x) if d else tuple(x)


def _dot(a, b):
    return sum(x*y for x,y in zip(a,b))


def _indicator(m,M):
    s = set(M)
    return tuple(int(i in s) for i in range(m))


@dataclass(frozen=True)
class Hull:
    basis: tuple
    samples: tuple
    equations: tuple
    calls: int


def parity_hull(n,edges,parity):
    """Equations returned as (integer vector, right hand side)."""
    edges = tuple(edges)
    if (not isinstance(n,int) or n<0 or not isinstance(parity,int)
        or any(not (isinstance(a,int) and isinstance(b,int) and 0<=a<n
            and 0<=b<n and isinstance(w,int)) for a,b,w in edges)):
        raise ValueError("invalid bipartite graph")
    parity %= 2
    m = len(edges)
    w = tuple(e[2] for e in edges)
    A = _opt(n,edges,parity,w)
    if A is None:
        return Hull((),(),(),1)
    B = _opt(n,edges,parity,[-x for x in w])
    calls = 2
    samples = dict.fromkeys((A,B))
    basis = [A]
    pending = [tuple(int(i==j) for j in range(m)) for i in range(m)]
    equations = []
    def extend(M):
        diff = [0]*m
        for j in M:
            diff[j] += 1
        for j in A:
            diff[j] -= 1
        scores = [_dot(x,diff) for x in pending]
        i = next(j for j,d in enumerate(scores) if d)
        pivot = pending[i]
        for j,(x,d) in enumerate(zip(pending,scores)):
            if d and j!=i:
                pending[j] = _primitive([a*scores[i]-b*d for a,b in zip(x,pivot)])
        pending.pop(i)
        basis.append(M)
    if A!=B:
        extend(B)
    while pending:
        x = pending[-1]
        val = sum(x[i] for i in A)
        for sign in (1,-1):
            calls += 1
            M = _opt(n,edges,parity,[sign*j for j in x])
            samples[M] = None
            if sum(x[i] for i in M)!=val:
                extend(M)
                break
        else:
            equations.append((pending.pop(),val))
    assert len(equations)+len(basis)==m+1
    return Hull(tuple(basis),tuple(samples),tuple(equations),calls)


def lift(edges,basis,modulus=4):
    """Return rational coefficients b with odd denominators such that
    w(M)-w(A)=modulus*b.(M-A) throughout the real affine hull.
    A is the first basis member. modulus must be a power of two.
    None means this particular proof cannot be obtained.
    """
    if not basis or modulus<=0 or modulus&(modulus-1):
        raise ValueError("nonempty basis and power-of-two modulus required")
    m = len(edges)
    anchor = _indicator(m,basis[0])
    a = _price(edges,basis[0])
    rows = []
    for M in basis[1:]:
        delta = _price(edges,M)-a
        if delta%modulus:
            return None
        rows.append([Fraction(x-y) for x,y in zip(_indicator(m,M),anchor)]
                    +[Fraction(delta//modulus)])
    def val(x):
        return (abs(x.numerator)&-abs(x.numerator))
    pivots = []
    for i in range(len(rows)):
        # Maintain odd denominators. Pick a coefficient with minimum
        # 2-adic valuation in the remaining coefficient submatrix.
        _,u,j = min((val(c),r,j) for r in range(i,len(rows))
                     for j,c in enumerate(rows[r][:-1]) if c)
        rows[i],rows[u] = rows[u],rows[i]
        p = rows[i][j]
        rows[i] = [x/p for x in rows[i]]
        if rows[i][-1].denominator%2==0:
            return None
        for k,row in enumerate(rows):
            if k!=i and row[j]:
                rows[k] = [x-row[j]*y for x,y in zip(row,rows[i])]
        pivots.append(j)
    b = [Fraction(0)]*m
    for j,row in zip(pivots,rows):
        b[j] = row[-1]
    assert all(v.denominator%2 for v in b)
    return tuple(b)


def solve(n,edges,target,*,mod4=False):
    """If mod4, decide a residue class. Otherwise test exact equality."""
    edges = tuple(edges)
    h = parity_hull(n,edges,target&1)
    if not h.basis:
        return Result("NO",reason="empty parity class")
    for M in h.samples:
        d = _price(edges,M)-target
        if (d%4 if mod4 else d)==0:
            return Result("YES",M,h.calls,"parity sample")
    a = _price(edges,h.basis[0])
    if not mod4:
        if not a<=target<=max(_price(edges,M) for M in h.samples):
            return Result("NO",probes=h.calls,reason="parity interval")
    modulus = 4 if mod4 else 2*(abs(a-target)&-abs(a-target))
    if lift(edges,h.basis,modulus) is not None:
        return Result("NO",probes=h.calls,reason="constant mod "+str(modulus))
    return Result("undecided",probes=h.calls)


def _test():
    from itertools import product
    from random import Random
    from verify_threshold_lattice import all_samples
    from collections import Counter
    stats = Counter()
    def check(n,edges):
        samples = all_samples(n,edges)
        for p in (0,1):
            inside = [(c,M) for c,M in samples if c%2==p]
            hull = parity_hull(n,edges,p)
            assert bool(inside)==bool(hull.basis)
            if inside:
                assert all(M in dict.fromkeys(m for c,m in inside) for M in hull.samples)
                assert _price(edges,hull.basis[0])==min(c for c,M in inside)
                assert max(_price(edges,M) for M in hull.samples)==max(c for c,M in inside)
                for c,M in inside:
                    assert all(sum(row[i] for i in M)==v for row,v in hull.equations)
                b = lift(edges,hull.basis)
                if b is not None:
                    A = hull.basis[0]
                    a = _price(edges,A)
                    for c,M in inside:
                        assert c-a==4*(sum(b[j] for j in M)-sum(b[j] for j in A))
                        assert (c-a)%4==0
            for t in (p,p+2):
                res = solve(n,edges,t,mod4=True)
                if res.status=="YES":
                    assert any(res.witness==M and (c-t)%4==0 for c,M in inside)
                if res.status=="NO":
                    assert not any((c-t)%4==0 for c,M in inside)
                stats[res.status] += 1
        for t in (0,2):
            res = solve(n,edges,t)
            if res.status=="YES":
                assert (t,res.witness) in samples
            if res.status=="NO":
                assert not any(c==t for c,M in samples)
            stats["exact "+res.status] += 1

    check(0,[])
    for colors in product((0,1,2,3,None),repeat=4):
        check(2,[(i//2,i%2,c) for i,c in enumerate(colors) if c is not None])
    rng = Random(37)
    for n in (3,4,5,6):
        for _ in range(18):
            es = [(i,i,rng.randrange(-5,6)) for i in range(n)]
            es.extend((rng.randrange(n),rng.randrange(n),rng.randrange(-5,6)) for _ in range(n+1))
            check(n,es)
    cube = [(i,j,int(c)) for i,row in enumerate(("020-","30-2","-001","3-20"))
            for j,c in enumerate(row) if c!="-"]
    check(4,cube)
    assert solve(4,cube,2,mod4=True).status=="NO"
    print(stats)

if __name__=="__main__":
    _test()
