"""Enumerate actual bipartite PMs, compute Taylor terms and their F2 ranks."""
from collections import Counter
from itertools import product
from math import comb


def gadget(n):
    # The number on each physical edge is its one-based index.
    edges = []
    for i in range(n):
        u, v, w = 3*i, 3*i+1, (3*i-1)%(3*n)
        a, c, d = 3*i, 3*i+1, 3*i+2
        edges.extend([(u,c), (v,c), (w,a), (w,c), (v,d), (3*i+2,d)])
    for i in range(n):
        edges.extend([(3*i+1,3*i), (3*i,3*i)])
    assert len(set(edges)) == 8*n
    return edges


def matchings(edges):
    rows = [[] for _ in range(1 + max(r for r,c in edges))]
    for e,(r,c) in enumerate(edges):
        rows[r].append((1<<e, 1<<c))

    def visit(i, used, elems):
        if i == len(rows):
            yield elems
            return
        for e,c in rows[i]:
            if not c & used:
                yield from visit(i+1, used|c, elems|e)
    return list(visit(0, 0, 0))


def leading(values):
    # Möbius transform in characteristic two. Use sparse monomial masks.
    terms = set()
    for m in values:
        s = m
        while True:
            terms.symmetric_difference_update((s,))
            if not s:
                break
            s = (s-1)&m
    j = min(bin(s).count("1") for s in terms)
    return j, {s for s in terms if bin(s).count("1") == j}


def rank_at_cut(terms, mask):
    cols = {}
    rows = Counter()
    for s in terms:
        rows[s & mask] ^= 1 << cols.setdefault(s & ~mask, len(cols))
    piv = {}
    for x in rows.values():
        while x:
            k = x.bit_length()
            if k in piv:
                x ^= piv[k]
            else:
                piv[k] = x
                break
    return len(piv)


def verify(n):
    edges = gadget(n)
    m = len(edges)
    values = matchings(edges)
    assert len(values) == 2**(n+1)
    assert all(any(t>>e&1 for t in values) for e in range(m))
    j,h = leading(values)
    xs = sum(1 << e for e in range(6*n+1,8*n,2))
    assert j == n and len(h) == 2*(4**n-2**n)
    def score(s):
        return sum(e+1 for e in range(m) if s>>e & 1)
    best = max(map(score,h))
    q = {s for s in h if score(s)==best}
    assert q == {xs ^ (3<<e) for e in range(6*n,8*n,2)}
    assert rank_at_cut(q, xs) == n
    print("L, h, j, |H|, |Q|, rank", n, len(values), j, len(h), len(q), rank_at_cut(q,xs))
    for b in range(1, 6):
        qt = {sum(x<<(m*i) for i,x in enumerate(terms)) for terms in product(q,repeat=b)}
        assert rank_at_cut(qt, sum(xs<<(m*i) for i in range(b))) == n**b


if __name__ == "__main__":
    for n in range(2,7):
        verify(n)
