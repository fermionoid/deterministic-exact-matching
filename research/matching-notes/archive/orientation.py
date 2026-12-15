"""Checkable sign correction on the h-minimal red layer. Standard Python 3."""
from itertools import combinations

from one_hit import Result, probe


def crosses(e, f):
    a, b = sorted(e[:2])
    c, d = sorted(f[:2])
    return a < c < b < d or c < a < d < b


def pair_key(e, f):
    if set(e[:2]) & set(f[:2]):
        return None
    return tuple(sorted(e[:2]+f[:2])), e[2]+f[2]


def certificate(n, edges, target, h):
    """Return (constant, sign_mask) for Q on all h-minimizers, or None.

    Low m+1 bits encode the constant and edge indicators; remaining bits
    encode unordered products. Eliminate products, retaining affine residues.
    Requires validated loopless input with endpoints numbered 0..n-1.
    """
    m = len(edges)
    basis = {}

    def product(i, j):
        if i == j:
            return 1 << (1+i)
        if i > j:
            i,j = j,i
        return 1 << (m+1+j*(j-1)//2+i)

    def reduce_pairs(x, add=False):
        while x.bit_length() > m+1:
            k = x.bit_length()-1
            if k not in basis:
                if add:
                    basis[k] = x
                return x
            x ^= basis[k]
        return x

    incident = [[] for _ in range(n)]
    red = []
    for i, (u,v,c) in enumerate(edges):
        incident[u].append(i)
        incident[v].append(i)
        if c:
            red.append(i)
    best = {}
    for i,j in combinations(range(m),2):
        key = pair_key(edges[i],edges[j])
        if key is not None:
            cost = h[i]+h[j]
            best[key] = min(cost,best.get(key,cost))
    Q = 0
    for i,j in combinations(range(m),2):
        e,f = edges[i],edges[j]
        key = pair_key(e,f)
        if key is None or h[i]+h[j] > best[key]:
            reduce_pairs(product(i,j),True)
        if crosses(e,f):
            Q ^= product(i,j)
    # Consequences of the vertex equations and the low bit of the red sum.
    for row, rhs in [(a,1) for a in incident] + [(red,target%2)]:
        for j in range(m):
            x = rhs << (1+j)
            for i in row:
                x ^= product(i,j)
            reduce_pairs(x,True)
    # Bit one of the red sum, via the parity of binom(target,2).
    x = target*(target-1)//2 % 2
    for i,j in combinations(red,2):
        x ^= product(i,j)
    reduce_pairs(x,True)
    remainder = reduce_pairs(Q)
    if remainder.bit_length() > m+1:
        return None
    return remainder & 1, remainder >> 1


def solve_layer(n, edges, target, h=None):
    """A signed probe certifies NO iff sign correction is proved sufficient."""
    edges = [tuple(e) for e in edges]
    h = [0]*len(edges) if h is None else list(h)
    if (not isinstance(n,int) or n < 0 or not isinstance(target,int)
            or len(h) != len(edges) or any(not isinstance(x,int) or x < 0 for x in h)
            or any(not (0 <= u < n and 0 <= v < n and u != v and c in (0,1))
                   for u,v,c in edges)):
        raise ValueError("invalid input")
    if n % 2 or not (0 <= target <= n//2):
        return Result("NO",reason="range")
    cert = certificate(n,edges,target,h)
    if cert is None:
        return Result("undecided",reason="no quadratic sign certificate")
    match = probe(n,edges,target,h,flips=cert[1])
    if match is not None:
        return Result("YES",match,1,"quadratic sign certificate")
    return Result("NO",probes=1,reason="quadratic sign certificate")
