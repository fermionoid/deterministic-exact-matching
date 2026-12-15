"""Exhaustive general-graph counterexample to section 18.1. Python 3.9+."""
from itertools import combinations_with_replacement
from collections import Counter


def add(x, y):
    a, b = x
    c, d = y
    z = ~(a|b)
    w = ~(c|d)
    return (a&w)|(b&d)|(c&z), (b&w)|(a&c)|(d&z)


def reduce3(x, pivots):
    a, b = x
    while a|b:
        i = ((a|b)&-(a|b)).bit_length()-1
        if i not in pivots:
            break
        p, q = pivots[i]
        a, b = add((a, b), (q, p) if (a>>i)&1 else (p, q))
    return a, b


def echelon(rows):
    ps = {}
    for v in rows:
        a,b = reduce3(v, ps)
        if a|b:
            i = ((a|b)&-(a|b)).bit_length()-1
            ps[i] = (a,b) if (a>>i)&1 else (b,a)
    return ps


def dot(a, b):
    p,q = a
    r,s = b
    return (bin((p&r)|(q&s)).count("1")-bin((p&s)|(q&r)).count("1"))%3


def dual(ps, m):
    for i in range(m):
        if i not in ps:
            a,b = 1<<i,0
            for j in sorted(ps, reverse=True):
                x = dot((a,b), ps[j])
                if x == 2: a |= 1<<j
                elif x: b |= 1<<j
            yield a,b


def idx(i,j):
    if i>j:
        i,j = j,i
    return j*(j+1)//2+i


def bitlist(v):
    while v:
        i = v & -v
        yield i.bit_length()-1
        v -= i


def generate(vs, edges, x=0):
    if not vs:
        yield x
        return
    i = (vs&-vs).bit_length()-1
    rest = vs ^ (1<<i)
    for j in bitlist(rest):
        e = edges.get((i,j))
        if e is not None:
            yield from generate(rest^(1<<j), edges,x|(1<<e))


def check():
    edges = [(0, 1), (0, 4), (0, 6), (0, 9), (1, 2), (1, 3), (1, 6),
             (2, 4), (2, 5), (2, 7), (3, 5), (3, 7), (3, 9), (4, 5),
             (4, 8), (4, 9), (6, 7), (6, 8), (7, 8), (8, 9)]
    red = {(0, 4), (0, 9), (2, 4), (2, 5), (4, 5), (4, 9)}
    n, m = 10, len(edges)
    ms = list(generate((1<<n)-1, {e:i for i,e in enumerate(edges)}))
    color = sum(1<<i for i,e in enumerate(edges) if e in red)
    z = sum(1<<i for i,e in enumerate(edges) if 0 in e)
    hist = Counter(bin(x&color).count("1") for x in ms)
    assert len(ms) == 22 and set(hist) == {1,2}
    k = m*(m+1)//2

    def multiply_by_edge(i, vector):
        return tuple(sum(1<<idx(i,j) for j in bitlist(v)) for v in vector)

    def square(v):
        r = (0,0)
        for i in bitlist(v):
            r = add(r, multiply_by_edge(i, (v,0)))
        return r

    # Work in all 210 monomials. Compute every conditional annihilator
    # from actual matchings, without any bipartite affine-hull hypothesis.
    equations = []
    for e in range(m):
        local = [x for x in ms if (x>>e)&1]
        ps = echelon((x,0) for x in local)
        kernel = list(dual(ps,m))
        assert len(kernel) == m-len(ps) == len(echelon(kernel))
        for v in kernel:
            assert all(dot(v,(x,0))==0 for x in local)
            equations.append(multiply_by_edge(e,v))

    q = echelon(equations)
    target = add(square(color), square(z)[::-1])
    values = [(sum(1<<idx(i,j) for i,j in
                   combinations_with_replacement(bitlist(x),2)),0) for x in ms]
    assert all(dot(y,v)==0 for v in equations+[target] for y in values)
    ranks = (len(q), len(echelon(equations+[target])), len(echelon(values)))
    assert ranks == (187,188,22)
    assert k == sum(ranks[1:]) and reduce3(target,q) != (0,0)
    print("red histogram", dict(hist), "ranks", ranks)


if __name__ == "__main__":
    check()
