"""Deterministic, parameter-dependent Exact Matching on arbitrary graphs.

Uses only the Python standard library and chord_rank.py / one_hit.py nearby.
With no cap the answer is exact. The worst-case probe count is exponential
in a computable rank. With max_rank supplied, "undecided" is possible.
Vertices are 0..n-1; an edge is (u,v,red_bit). Parallel edges keep their IDs.
"""
from dataclasses import dataclass
from itertools import combinations
from random import Random

from chord_rank import _basis, _completion, _parity, _signs
from one_hit import Result, probe


def _indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def _parametrize(n, edges, r):
    """One affine expression per edge. High bit is the constant."""
    m = len(edges)
    vertex = [0]*n
    red = 0
    equations = []
    for i,(u,v,c) in enumerate(edges):
        if u == v:
            equations.append(1 << (i+1))
            continue
        vertex[u] |= 1 << i
        vertex[v] |= 1 << i
        if c:
            red |= 1 << i
    equations.extend((v << 1) | 1 for v in vertex)
    equations.append((red << 1) | (r & 1))
    pivots = _basis(equations)
    if 0 in pivots:
        return None
    free = tuple(i for i in range(m) if i+1 not in pivots)
    k = len(free)
    forms = [0]*m
    for j,i in enumerate(free):
        forms[i] = 1 << j
    for i,row in sorted(pivots.items()):
        val = (row & 1) << k
        for j in _indices((row >> 1) ^ (1 << (i-1))):
            val ^= forms[j]
        forms[i-1] = val
    return free,forms


def _product(a,b,k):
    """Multiply two affine Boolean forms, ignoring the constant term."""
    mask = (1 << k)-1
    x,y = a & mask,b & mask
    result = x & y
    if a >> k:
        result ^= y
    if b >> k:
        result ^= x
    for j in _indices(x | y):
        bits = (y if x >> j & 1 else 0) ^ (x if y >> j & 1 else 0)
        result ^= (bits & ((1 << j)-1)) << (k+j*(j-1)//2)
    return result


def _decode(poly,k):
    rows = [0]*k
    for j in range(k):
        small = (poly >> (k+j*(j-1)//2)) & ((1 << j)-1)
        rows[j] |= small
        for i in _indices(small):
            rows[i] |= 1 << j
    return rows,poly & ((1 << k)-1)


def _polys(edges, forms, k):
    """Equivalent sign polynomials on the target layer, up to constants."""
    basis = {}
    def reduce_row(x, store=False):
        while x.bit_length() > k:
            i = x.bit_length()-1
            if i not in basis:
                if store:
                    basis[i] = x
                break
            x ^= basis[i]
        return x
    q = red_pairs = 0
    for j,(c,d,is_red) in enumerate(edges):
        for i in range(j):
            a,b,other_red = edges[i]
            incident = a == c or a == d or b == c or b == d
            crosses = a < c < b < d or c < a < d < b
            rr = is_red and other_red
            if incident or crosses or rr:
                p = _product(forms[i],forms[j],k)
                if incident:
                    reduce_row(p,True)
                elif crosses:
                    q ^= p
                if rr:
                    red_pairs ^= p
    yield q
    yield q ^ red_pairs
    yield reduce_row(q)
    reduce_row(red_pairs,True)
    yield reduce_row(q)


@dataclass(frozen=True)
class Plan:
    variables: tuple
    basis: tuple
    flips: int
    score: int

    @property
    def rank(self):
        return len(self.basis)


def plan(n, edges, r):
    """Compute a certificate on canonical, non-loop input. None means inconsistent."""
    p = _parametrize(n,edges,r)
    if p is None:
        return None
    free,forms = p
    k = len(free)
    def lift(x):
        return sum(1 << free[i] for i in _indices(x))
    best = None
    for polynomial in sorted(set(_polys(edges,forms,k))):
        rows,a = _decode(polynomial,k)
        diag = _completion(rows)
        basis,adjust = _signs(rows,diag)
        key = (len(basis),bin(diag).count("1"))
        if best is None or key < best[0]:
            best = (key,Plan(free,tuple(map(lift,basis)),lift(a ^ adjust),lift(diag)))
    return best[1]


def solve(n, edges, r, *, max_rank=None):
    edges = tuple(edges)
    if (not isinstance(n,int) or n < 0 or not isinstance(r,int)
            or (max_rank is not None and (not isinstance(max_rank,int) or max_rank < 0))):
        raise ValueError("invalid parameters")
    ids = []
    canonical = []
    for i,(u,v,c) in enumerate(edges):
        if not (isinstance(u,int) and isinstance(v,int) and 0 <= u < n and
                0 <= v < n and c in (0,1)):
            raise ValueError("invalid edge")
        if u != v:
            ids.append(i)
            canonical.append((min(u,v),max(u,v),int(c)))
    if n%2 or not 0 <= r <= n//2:
        return Result("NO",reason="range")
    if n == 0:
        return Result("YES",reason="empty")
    cert = plan(n,canonical,r)
    if cert is None:
        return Result("NO",reason="inconsistent parity equations")
    reason = "rank="+str(cert.rank)
    if max_rank is not None and cert.rank > max_rank:
        return Result("undecided",reason=reason)
    scores = [(cert.score >> i) & 1 for i in range(len(canonical))]
    for t in range(1 << cert.rank):
        f = cert.flips
        for j in _indices(t):
            f ^= cert.basis[j]
        w = probe(n,canonical,r,scores,f)
        if w is not None:
            return Result("YES",tuple(ids[i] for i in w),t+1,reason)
    return Result("NO",probes=1 << cert.rank,reason=reason)


def _brute(n, edges):
    adj = [[] for _ in range(n)]
    for u,v,c in edges:
        if u != v:
            adj[u].append((1 << v,c))
            adj[v].append((1 << u,c))
    table = {0:1}
    def visit(mask):
        if mask not in table:
            u = (mask & -mask).bit_length()-1
            x = 0
            for b,c in adj[u]:
                if mask & b:
                    x |= visit(mask ^ (1 << u) ^ b) << c
            table[mask] = x
        return table[mask]
    return visit((1 << n)-1)


def _test():
    from itertools import product
    checked = 0
    worst = 0
    def check(n, edges):
        nonlocal checked, worst
        bits = _brute(n,edges)
        for r in range(n//2+1):
            result = solve(n,edges,r)
            assert result.status == ("YES" if (bits >> r)&1 else "NO"), (edges,r,result)
            worst = max(worst,result.probes)
            if result.status == "YES":
                got = [edges[i] for i in result.witness]
                assert sorted(t for u,v,_ in got for t in (u,v)) == list(range(n))
                assert sum(c for _,_,c in got) == r
            checked += 1
    check(0, [])
    check(1, [(0,0,1)])
    for colours in product((0,1,None), repeat=6):
        check(4, [(u,v,c) for (u,v),c in zip(combinations(range(4),2),colours)
                  if c is not None])
    rng = Random(2930)
    for n in (6,8,10,12):
        for _ in range(80):
            edges = [(v,v+1,rng.randrange(2)) for v in range(0,n,2)]
            edges += [(rng.randrange(n),rng.randrange(n),rng.randrange(2))
                      for _ in range(rng.randrange(n,2*n+1))]
            check(n,edges)
    # A signed cancellation on the first probe need not be a NO.
    k33 = [(u,v,0) for u in range(3) for v in range(3,6)]
    check(6,k33)
    assert solve(6,k33,0,max_rank=0).status == "undecided"
    assert solve(6,k33,-1).status == solve(6,k33,4).status == "NO"
    print(checked, "graph-target pairs incl. multigraphs, worst probes",worst)
    # Section 31.5. Only build the plans: the uncapped loop really
    # would have to try all 2**cert.rank probes on these NO instances.
    ranks = []
    for s in (6,7,8,9,10,12):
        edges = [(3*i+u,3*s+3*((i+j)%s)+v,int(j and (i,u,v)!=(0,0,0)))
                 for i in range(s) for u in range(3) for v in range(3)
                 for j in (0,1)]
        cert = plan(6*s,edges,4)
        assert cert is not None and cert.rank >= s
        ranks.append((s,len(cert.variables),cert.rank))
    print("NO instance plans (layers, free variables, rank)",ranks)


if __name__ == "__main__":
    _test()
