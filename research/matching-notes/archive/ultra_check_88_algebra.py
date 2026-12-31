"""Round 88. Compare full Leibniz/Pfaffian expansions against compressed matrices."""
from functools import lru_cache
from itertools import product
from random import Random

P = 1000003
RNG = Random(880174)


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def transp(a):
    return list(zip(*a))


def mult(a, b):
    bt = transp(b)
    return [[sum(u*v for u, v in zip(row, col)) % P for col in bt] for row in a]


def elimination(a, need_inverse=False):
    n = len(a)
    aug = [list(row)+r for row, r in zip(a, eye(n))] if need_inverse else [list(r) for r in a]
    d = 1
    for i in range(n):
        h = next((j for j in range(i, n) if aug[j][i]), None)
        if h is None:
            assert not need_inverse
            return 0
        if h != i:
            aug[i], aug[h] = aug[h], aug[i]
            d = -d
        d = d*aug[i][i] % P
        z = pow(aug[i][i], -1, P)
        aug[i] = [z*x % P for x in aug[i]]
        for j in (range(n) if need_inverse else range(i+1, n)):
            if i != j and aug[j][i]:
                c = aug[j][i]
                aug[j] = [(x-c*y) % P for x, y in zip(aug[j], aug[i])]
    return [r[n:] for r in aug] if need_inverse else d


def expand(a, skew):
    n = len(a)

    @lru_cache(None)
    def rec(mask):
        if mask == 0:
            return 1
        if skew:
            first = mask & -mask
            row = first.bit_length()-1
            mask ^= first
        else:
            row = n-mask.bit_count()
        left, sign, value = mask, 1, 0
        while left:
            h = left & -left
            left ^= h
            value += sign*a[row][h.bit_length()-1]*rec(mask ^ h)
            sign *= -1
        return value % P
    return rec((1 << n)-1)


def interpolate(values, width, ell):
    inv = elimination([[pow(i, j, P) for j in range(width)] for i in range(width)], True)
    for i in range(ell):
        values = {e: sum(inv[e[i]][j]*values[e[:i]+(j,)+e[i+1:]]
                         for j in range(width)) % P for e in values}
    return values


def check(ell, b, skew, singular):
    block = 2*b if skew else b
    k = ell*block
    n = (8 if skew else 6) if singular else (k+2 if skew else k+1)
    # In singular tests C has zero last row/column. In full-rank tests
    # one rank contribution is deliberately omitted when b > 1.
    def random_matrix(n1, n2):
        return [[RNG.randrange(P) for _ in range(n2)] for _ in range(n1)]
    c = random_matrix(n, n)
    if skew:
        c = [[(v-c[j][i]) % P for j, v in enumerate(r)] for i, r in enumerate(c)]
    if singular:
        for i in range(n):
            c[i][-1] = c[-1][i] = 0
    assert (expand(c, skew) == 0) == singular
    u = random_matrix(n, k)
    if b > 1 and not singular:
        for row in u:
            row[-1] = 0
    v = u if skew else random_matrix(n, k)
    us, vs = transp(u), transp(v)
    terms = []
    for var in range(ell):
        a = [[0 for j in range(n)] for i in range(n)]
        for t in range(var*block, (var+1)*block):
            for i in range(n):
                for j in range(n):
                    if skew:
                        a[i][j] += (-1)**(t % 2)*us[t][i]*us[t ^ 1][j]
                    else:
                        a[i][j] += us[t][i]*vs[t][j]
        terms.append(a)

    def matrix(point):
        return [[(c[i][j]+sum(x*a[i][j] for x, a in zip(point, terms))) % P
                 for j in range(n)] for i in range(n)]
    shift = list(range(2, ell+2))
    base = matrix(shift)
    f0 = expand(base, skew)
    assert f0 != 0
    kern = mult(transp(v), mult(elimination(base, True), u))
    if skew:
        assert all((kern[i][j]+kern[j][i]) % P == 0 for i in range(k) for j in range(k))
    width = block+1
    direct, small = {}, {}
    for x in product(range(width), repeat=ell):
        full = matrix([a+t for a, t in zip(shift, x)])
        direct[x] = expand(full, skew)*pow(f0, -1, P) % P
        reduced = eye(k)
        for i in range(k):
            source = i ^ int(skew)
            factor = -1 if skew and i % 2 else 1
            for j in range(k):
                reduced[i][j] = (reduced[i][j]+factor*x[i//block]*kern[source][j]) % P
        small[x] = elimination(reduced)
    coeff = interpolate(direct, width, ell)
    rhs = interpolate(small, width, ell)
    assert all(max(e) <= b for e, val in coeff.items() if val)
    assert any(max(e) == b for e, val in coeff.items() if val)
    if skew:
        zero = (0,)*ell
        assert rhs[zero] == 1
        root = {zero: 1}
        for e in sorted(rhs, key=sum):
            if e == zero:
                continue
            total = 0
            for f in product(*(range(v+1) for v in e)):
                if f != zero and f != e:
                    total += root[f]*root[tuple(a-z for a, z in zip(e, f))]
            root[e] = (rhs[e]-total)*pow(2, -1, P) % P
        assert root == coeff
    else:
        assert rhs == coeff
    return len(coeff)


if __name__ == "__main__":
    for skew in (False, True):
        for singular in (False, True):
            parts = [check(l, b, skew, singular) for l, b in
                     [(1, 1), (2, 1), (2, 2), (2, 3), (3, 2)]]
            print("Pf" if skew else "det", "singular" if singular else "regular",
                  "grid sizes", parts, "total", sum(parts))

