"""Optimal auxiliary cost per residue using an explicit cut or interval bound.

A smaller bound only returns true witnesses and upper bounds on optimal costs.
The proofs certify completeness for the whole graph under their stated bounds.
Vertices are integers 0,...,n-1. The default path order is this numbering.
"""
from fractions import Fraction
from cut_residue import small_cuts
from paired_intervals import runs


def optimal(n, edges, q, *, cut=None, intervals=None):
    """edges = list of (u,v,label,cost), cut = (list of endpoint pairs, cap).

    Alternatively set intervals to a nonnegative integer. Prices use exact
    integer or Fraction arithmetic. Output maps residues to (cost, edge ids).
    This function does not try to certify a bound or the input promises.
    """
    if not (isinstance(n, int) and isinstance(q, int)) or n < 0 or q < 1:
        raise ValueError('invalid n or modulus')
    if (cut is None) == (intervals is None):
        raise ValueError('provide exactly one bound')
    if cut is not None:
        ref, cap = cut
        if not isinstance(cap, int) or cap < 0:
            raise ValueError('invalid cut bound')
        if not all(isinstance(u, int) and isinstance(v, int) and
                   0 <= u < n and 0 <= v < n and u != v for u, v in ref):
            raise ValueError('invalid reference endpoints')
        if cap >= len(ref):
            allowed = lambda mask: True
        else:
            allowed = small_cuts(n, ref, cap).__contains__
    else:
        if not isinstance(intervals, int) or intervals < 0:
            raise ValueError('invalid interval bound')
        allowed = lambda mask: runs(mask) <= intervals
    if n % 2:
        return {}
    if not n:
        return {0: (0, ())}
    bins = [dict() for _ in range(1 + n // 2)]

    def put(out, r, c, ids):
        if r not in out or out[r][0] > c:
            out[r] = (c, ids)

    for i, (u, v, label, cost) in enumerate(edges):
        if not (isinstance(u, int) and isinstance(v, int) and
                0 <= u < n and 0 <= v < n and u != v and
                isinstance(label, int) and isinstance(cost, (int, Fraction))):
            raise ValueError('invalid edge')
        mask = (1 << u) | (1 << v)
        if allowed(mask):
            put(bins[1].setdefault(mask, {}), label % q, cost, (i,))
    for size in range(2, n // 2 + 1):
        for k in range(1, size // 2 + 1):
            for left, a in bins[k].items():
                for right, b in bins[size-k].items():
                    if left & right or (2*k == size and right < left):
                        continue
                    both = left | right
                    if not allowed(both):
                        continue
                    out = bins[size].setdefault(both, {})
                    for x, (c, u) in a.items():
                        for y, (d, v) in b.items():
                            put(out, (x+y) % q, c+d, u+v)
    return bins[-1].get((1 << n)-1, {})
