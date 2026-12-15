"""Exact-weight solutions of binary linear systems in the central range.

Columns are nonnegative integers with bit rows, numbered from zero.
A list is a witness, None is a proof of nonexistence. Outside the proved
range the routine raises OutsideRange unless an immediate test settles it.
No optional dependencies.
"""
from itertools import combinations


class OutsideRange(ValueError):
    pass


class Basis:
    def __init__(self, values=()):
        self.table = {}
        for j, value in enumerate(values):
            self.add(value, 1 << j)

    def reduce(self, v):
        c = 0
        while v:
            row = self.table.get(v.bit_length())
            if row is None:
                break
            v ^= row[0]
            c ^= row[1]
        return v, c

    def add(self, v, w):
        v, c = self.reduce(v)
        if v:
            self.table[v.bit_length()] = (v, c ^ w)
        return bool(v)

    def __len__(self):
        return len(self.table)


def xor(values):
    s = 0
    for v in values:
        s ^= v
    return s


def affine_rank(x):
    return len(Basis(v ^ x[0] for v in x))


def paired(x, d):
    """Output independent pairs, unused list, and corank-one flag."""
    m = len(x)
    assert m >= 2*d
    pairs = []
    left = list(range(m))
    while len(pairs) < d:
        h = len(pairs)
        space = Basis(x[a]^x[b] for a,b in pairs)
        assert len(space) == h
        a = left[0]
        t = next((j for j in left[1:] if space.reduce(x[a]^x[j])[0]), None)
        if t is not None:
            pairs.append((a, t))
            left.remove(t)
            left.remove(a)
            continue
        i = next(i for i,(p,_) in enumerate(pairs) if space.reduce(x[p]^x[a])[0])
        if len(left) > 2:
            j, k = next((b,c) for b,c in combinations(left[:3], 2)
                        if not (space.reduce(x[b]^x[c])[1] >> i) & 1)
            p, q = pairs[i]
            pairs[i] = p, j
            pairs.append((q, k))
            left.remove(j)
            left.remove(k)
            continue

        assert len(left) == 2 and h == d-1
        a,b = left
        s = xor(x)
        if s == 0:
            pairs.append((a,b))
            return pairs, [], True
        _, w = space.reduce(s)
        j = (w & -w).bit_length()-1
        if space.reduce(x[pairs[j][0]]^x[a])[0]:
            p,q = pairs[j]
            pairs[j] = p,a
            pairs.append((q,b))
        elif (w >> i) & 1:
            p,q = pairs[i]
            pairs[i] = p,a
            pairs.append((q,b))
        else:
            p,q = pairs[i]
            r,t = pairs[j]
            pairs[i] = p,r
            pairs[j] = q,t
            pairs.append((a,b))
        left = []
    return pairs, left, False


def from_pairs(x, y, pairs, fixed=(), defect=False, want_size=False):
    """Find a transversal allowing up to six 0/2 exceptions for a one-dimensional quotient."""
    d = len(pairs)
    diffs = [x[a]^x[b] for a,b in pairs]
    basis = Basis(diffs)
    if len(basis) != d-int(defect):
        raise ValueError('invalid rank promise')
    rhs = y ^ xor(x[a] for a,_ in pairs) ^ xor(x[a] for a in fixed)
    rem, sol = basis.reduce(rhs)
    def emit(mask, doubled):
        ids = list(fixed)
        for j,(a,b) in enumerate(pairs):
            if j in doubled:
                if mask >> j & 1:
                    ids.extend((a,b))
            else:
                ids.append(b if mask >> j & 1 else a)
        assert len(ids) == len(fixed)+d and xor(x[i] for i in ids)==y
        return (ids,len(doubled)) if want_size else ids
    if not rem:
        return emit(sol,())
    if defect:
        assert xor(diffs) == 0
    # Here rhs may supply the missing quotient bit even for independent pairs.
    coeff = []
    for a,_ in pairs:
        u = x[a] ^ x[pairs[0][0]]
        j = int(bool(basis.reduce(u)[0]))
        a0, ci = basis.reduce(u ^ (rhs if j else 0))
        if a0:
            raise ValueError('incompatible target')
        coeff.append((ci << 1) | j)
    for h in (2,4,6):
        for I in combinations(range(d),h):
            t = xor(coeff[i] for i in I)
            if t & 1:
                u = t >> 1
                if 2*sum((u >> j)&1 for j in I)==h:
                    return emit(u,I)
    return None


def central(columns, k, y):
    """Return k distinct column indices with XOR y, or None in proved NO cases."""
    x = tuple(columns)
    m = len(x)
    if y < 0 or any(v < 0 for v in x):
        raise ValueError('negative bit vector')
    if not 0 <= k <= m:
        return None
    if not k:
        return [] if not y else None
    if k == m:
        return list(range(m)) if xor(x)==y else None
    span = Basis(v^x[0] for v in x)
    if span.reduce(y ^ (x[0] if k%2 else 0))[0]:
        return None
    d = len(span)
    if min(k,m-k) < d:
        raise OutsideRange((k,m,d))
    pairs, left, defect = paired(x,d)
    return from_pairs(x, y, pairs, left[:k-d], defect)


def graph_system(n, edges):
    """Binary incidence columns. A loop contributes two and thus cancels."""
    if n < 0:
        raise ValueError(n)
    if any(not (0 <= u < n and 0 <= v < n) for u,v in edges):
        raise ValueError('bad incidence')
    return [(1 << u)^(1 << v) for u,v in edges]


def central_join(n, edges, terminals, k):
    """Exact size of a binary T-join, indexed parallel edges allowed."""
    if not all(0<=i<n for i in terminals):
        raise ValueError('bad terminal')
    return central(graph_system(n,edges), k, xor(1<<i for i in set(terminals)))


def through_first_layer(columns, k, y):
    """Extend central() to d-1 <= k <= m-d+1, if m >= 2d-1 or m == 2d-2 with nonzero XOR."""
    x = tuple(columns)
    try:
        return central(x,k,y)
    except OutsideRange:
        pass
    m = len(x)
    d = affine_rank(x)
    if m == 2*d-2 and k == d-1 and xor(x):
        pairs, rest, defect = paired(x,d-1)
        assert not rest and not defect
        return from_pairs(x,y,pairs)
    if m < 2*d-1 or min(k,m-k) != d-1:
        raise OutsideRange((k,m,d))
    if k > m-k:
        ans = through_first_layer(x,m-k,y^xor(x))
        if ans is None:
            return None
        dropped = set(ans)
        return [i for i in range(m) if i not in dropped]
    if m == 2*d-1:
        a = xor(x)
        sol = central(x+(a,), d, y^a)
        if sol is None:
            return None
        chosen = set(sol)
        return [i for i in range(m) if (m in chosen)==(i in chosen)]

    pairs, rest, defect = paired(x,d)
    if defect:
        for i in range(d):
            sub = pairs[:i]+pairs[i+1:]
            b = Basis(x[a]^x[c] for a,c in sub)
            if not b.reduce(y^xor(x[a] for a,_ in sub))[0]:
                return from_pairs(x,y,sub)
        raise AssertionError('two cosets missing')

    # Equivalent unnormalised equations keep the original first endpoint.
    b = Basis(x[a]^x[c] for a,c in pairs)
    origin = x[rest[0]] if rest else x[0]
    coords = [b.reduce(v^origin)[1] for v in x]
    rhs = b.reduce(y ^ (origin if k%2 else 0))[1] ^ xor(coords[a] for a,_ in pairs)
    for t in range(min(2,len(rest))+1):
        for extra in combinations(rest,t):
            base = rhs ^ xor(coords[i] for i in extra)
            for s in range(t+1,min(5-t,d)+1,2):
                for I in combinations(range(d),s):
                    u = base ^ xor(coords[pairs[i][0]] for i in I)
                    if 2*sum(u>>i&1 for i in I) != s-t-1:
                        continue
                    ans = list(extra)
                    for i,pair in enumerate(pairs):
                        v = (u>>i)&1
                        if i not in I:
                            ans.append(pair[v])
                        elif v:
                            ans.extend(pair)
                    assert len(ans)==k and xor(x[j] for j in ans)==y
                    return ans
    return None
