"""Small exact checks with no representation theory or numeric evaluation."""
from collections import Counter
from math import factorial
from functools import lru_cache

from interior import Core, build, example


def spectrum(matrix):
    """Every coefficient of the unsigned count polynomial by column subsets."""
    n = len(matrix)
    states = {0: [1]}
    for i, row in enumerate(matrix):
        out = {}
        for used, poly in states.items():
            for j, e in enumerate(row):
                if used >> j & 1:
                    continue
                target = used | (1 << j)
                if target not in out:
                    out[target] = [0]*(i+2)
                coeffs = out[target]
                shift = int(e == 'R')
                for k, v in enumerate(poly):
                    coeffs[k+shift] += v
        states = out
    return states[(1 << n)-1]


def signed(matrix, r):
    """Exact [z^r] determinant with both exponents, by cofactor expansion.

    Columns keep their original indices for weights and their current
    indices for signs. A separate scalar bound prunes empty suffixes.
    """
    n = len(matrix)
    full = (1 << n)-1

    @lru_cache(None)
    def limits(mask):
        if not mask:
            return 0, 0
        i = n-mask.bit_count()
        low, high = n+1, -1
        for j in range(n):
            if mask >> j & 1:
                a, b = limits(mask ^ (1 << j))
                shift = matrix[i][j] == "R"
                low, high = min(low, a+shift), max(high, b+shift)
        return low, high

    @lru_cache(None)
    def solve(mask, target):
        if not mask:
            return {(0, 0): 1} if target == 0 else {}
        low, high = limits(mask)
        if not low <= target <= high:
            return {}
        i = n-mask.bit_count()
        acc = Counter()
        sign = 1
        for j in range(n):
            if not mask >> j & 1:
                continue
            for (x, y), v in solve(mask ^ (1 << j), target-(matrix[i][j] == "R")).items():
                acc[x+i*j, y+i*j*j] += sign*v
            sign = -sign
        return {k: v for k, v in acc.items() if v}

    result = solve(full, r)
    solve.cache_clear()
    limits.cache_clear()
    return result


def witnesses(matrix, r):
    """Enumerate using only the color constraint, for the small examples."""
    n = len(matrix)
    order = sorted(range(n), key=lambda i: matrix[i].count('B' if r <= n//2 else 'R'))
    current = [0]*n

    def dfs(h, mask, need):
        if not 0 <= need <= n-h:
            return
        if h == n:
            yield tuple(current)
            return
        i = order[h]
        for j, e in enumerate(matrix[i]):
            if not mask >> j & 1:
                current[i] = j
                yield from dfs(h+1, mask | (1 << j), need-(e == 'R'))

    yield from dfs(0, 0, r)


def scores(p):
    return sum(i*j for i, j in enumerate(p)), sum(i*j*j for i, j in enumerate(p))


def parity(p):
    return sum(y > x for i, x in enumerate(p) for y in p[:i]) % 2


def orbits(board, r):
    total = 0
    for p in witnesses(board.matrix, r):
        q = board.partner(p)
        assert p != q and board.partner(q) == p
        assert parity(p) != parity(q) and scores(p) == scores(q)
        assert board.count(p) == board.count(q)
        total += 1
    return total//2


def control(n, target, s, d):
    """Abstract cores with just two choices each. Use constant factors."""
    cores = [Core((i, i+1), (i, i+1), (0, 1), (1, 0)) for i in range(0, 2*(d+1), 2)]
    return build(n, target, s, cores)


def check_range(limit=12):
    trials = 0
    for n in range(6, limit+1):
        for r in range(1, n):
            m = min(r, n-r)
            for d in range(1, m+1):
                h = 2*(d+1)
                for s in range(1, h+1):
                    if not 0 <= n-2*s-(m-d)-h < h:
                        continue
                    b = control(n, r, s, d)
                    for side in (b.matrix, tuple(zip(*b.matrix))):
                        for row in side:
                            assert min(row.count("R"), row.count("B")) >= s
                    observed = spectrum(b.matrix)
                    if b.majority == "R":
                        observed.reverse()
                    assert sum(observed) == factorial(n)
                    assert all(bool(v) == (j >= m-d) for j, v in enumerate(observed))
                    trials += 1
    return trials


def run():
    print("Consecutive count and degree checks", check_range())
    for n, r in [(12, 1), (12, 11), (13, 2), (13, 11)]:
        b = example(n, r)
        counts = spectrum(b.matrix)
        assert sum(counts) == factorial(n)
        ordered = counts if b.majority == "B" else counts[::-1]
        assert [j for j, v in enumerate(ordered) if v] == list(range(b.q, n+1))
        for c in b.cores:
            for f in ((lambda i, j: i*j), (lambda i, j: i*j*j)):
                x, y = c.exponents(f)
                assert x == y
        for j in (b.q, b.q+1):
            red = j if b.majority == "B" else n-j
            assert not signed(b.matrix, red)
            assert 2*orbits(b, red) == counts[red]
        neighbor = b.q+2 if b.majority == "B" else n-b.q-2
        other = signed(b.matrix, neighbor)
        assert other
        print("Size", n, "target", r, "witnesses", counts[r],
              "neighbor", neighbor, "nonzero monomials", len(other))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    run()
