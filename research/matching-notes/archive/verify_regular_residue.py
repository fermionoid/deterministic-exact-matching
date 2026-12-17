"""Independent finite checks for the spectral/cut filters and residue lists."""
from itertools import combinations, product
from random import Random
from collections import Counter
from sys import argv

if __package__:
    from .regular_residue import _psd, _spectral, _odd_cuts, certificate, residues, radius, ordinary_radius
    from .verify_mirror_short import all_pm
else:
    from regular_residue import _psd, _spectral, _odd_cuts, certificate, residues, radius, ordinary_radius
    from verify_mirror_short import all_pm


def det(a):
    if not a:
        return 1
    return sum((-1)**i * x * det([row[:i] + row[i+1:] for row in a[1:]])
               for i, x in enumerate(a[0]) if x)


def all_minors(a):
    return all(det([[a[i][j] for j in S] for i in S]) >= 0
               for k in range(1, len(a) + 1) for S in combinations(range(len(a)), k))


def check(rng, n, pairs, stats):
    d = 3
    adjacent = [[0] * n for _ in range(n)]
    for u, v in pairs:
        adjacent[u][v] += 1
        adjacent[v][u] += 1
    assert all(sum(row) == d for row in adjacent)
    masks = [i for i in range(1, 1 << (n - 1)) if bin(i).count("1") % 2]
    expected = all(sum((mask >> u ^ mask >> v) & 1 for u, v in pairs) > d
                   for mask in masks if 3 <= bin(mask).count("1") <= n - 3)
    assert _odd_cuts(n, pairs, d) == expected
    stats["cut tests"] += 1
    cert = certificate(n, pairs)
    if cert is not None:
        assert expected and cert[0] == d
        stats["certified"] += 1
    if n <= 6:
        first = None
        positive = None
        for h in [1, 2, 4]:
            if h > n:
                break
            assert _spectral(adjacent, d, h) == all(
                all_minors([[h*(sign * adjacent[i][j] + shift) + (h*d-1 if i == j else 0)
                             for i in range(n)] for j in range(n)])
                for (sign, shift) in [(1, 0), (-1, 1)])
            if first is None and _spectral(adjacent, d, h):
                first = h
            test = [[h*(1-adjacent[i][j]) + (h*d-1 if i==j else 0)
                     for i in range(n)] for j in range(n)]
            assert _spectral(adjacent,d,h,True) == all_minors(test)
            if positive is None and all_minors(test):
                positive = h
            stats["ordinary spectral tests"] += 1
            stats["spectral tests"] += 1
        assert cert == ((d, first) if first is not None and expected else None)
        cert2 = certificate(n,pairs,ordinary=True)
        assert cert2 == ((d,positive) if positive is not None and expected else None)
    E = [(u, v, rng.randrange(-3000, 3001)) for u, v in pairs]
    table = all_pm(n, E)
    for q in [1, 2, 5, 13]:
        ans = residues(n, E, q)
        assert set(ans) == {w % q for w in table.values()}
        assert all(M in table and table[M] % q == r for r, M in ans.items())
        stats["tables"] += 1
        stats["witnesses"] += len(ans)


def main():
    full = "--full" in argv
    rng = Random(20261213)
    stats = Counter()
    for entries in product(range(-2, 3) if full else range(-1, 2), repeat=6):
        a, b, c, d, e, f = entries
        mat = [[a,b,c], [b,d,e], [c,e,f]]
        assert _psd(mat) == all_minors(mat)
        stats["symmetric"] += 1
    for n in (2, 4, 6):
        possible = list(combinations(range(n), 2))
        for pairs in combinations(possible, 3*n//2):
            if all(sum(u in edge for edge in pairs) == 3 for u in range(n)):
                check(rng, n, pairs, stats)
    for n in range(2, 15 if full else 11, 2):
        for _ in range(70 if full else 4):
            # Alternate Hamiltonian edges ensure connectivity, repeated edges allowed.
            seq = list(range(n))
            rng.shuffle(seq)
            check(rng, n, [(i, (i+1) % n) for i in range(n)]
                  + list(zip(seq[::2], seq[1::2])), stats)
    assert residues(0, [], 3) == {0: ()}
    assert residues(4, [(1,2,1)], 2) == {}
    assert residues(3, [(0,0,0)], 5) == {}
    assert certificate(4, list(combinations(range(4), 2))) == (3,1)
    assert certificate(6, [(i,j) for i in range(3) for j in range(3,6)]) is None
    assert certificate(6, [(i,j) for i in range(3) for j in range(3,6)],ordinary=True)==(3,1)
    assert ordinary_radius(10,3,1,1)==0
    assert ordinary_radius(10,3,1,2)==5
    assert 0 < ordinary_radius(1 << 900,3,1,2) < 1 << 899
    assert 0 < radius(1 << 600, 3, 1, 2) < 1 << 599
    print(dict(stats))


if __name__ == "__main__":
    main()
