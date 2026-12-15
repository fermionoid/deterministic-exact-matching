"""Finite checks of the phase and path lemmas in beyond-two.md."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations
from math import comb, factorial
from random import Random

from birkhoff import one_cycle, tableaux
from phase import (character_grid, character_mass, collision, convolve,
                   density_update, evaluate, lift_cycle, overlap, path_grid,
                   perm_scores, permanent, phase, rectangle)


# Normalized xor labeling in four bits. A six-cycle may be balanced.
LABELS = ((0, 0, 0, 0), (0, 8, 4, 13), (0, 3, 14, 4), (0, 12, 5, 1))


def cycle_types():
    values = {}
    for p in permutations(range(4)):
        values[p] = LABELS[1][p[1]] ^ LABELS[2][p[2]] ^ LABELS[3][p[3]]
    both = Counter()
    for p, q in combinations(values, 2):
        if values[p] != values[q]:
            continue
        length = len(one_cycle(p, q))
        assert length in (0, 3)
        both[2*length] += 1
    assert both[6] and len(set(values.values())) == 14
    assert 24+2*sum(both.values()) == collision(LABELS) == 48
    return both


def s4():
    table = {lam: {} for lam in ((4,), (3, 1), (2, 2), (2, 1, 1), (1, 1, 1, 1))}
    for p in permutations(range(4)):
        fixed = sum(i == j for i, j in enumerate(p))
        pairs = sum(p[i] == j and p[j] == i for i, j in combinations(range(4), 2))
        sign = (-1)**sum(p[i] > p[j] for i, j in combinations(range(4), 2))
        values = (1, fixed-1, comb(fixed, 2)+pairs-fixed, sign*(fixed-1), sign)
        for t, v in zip(table.values(), values):
            t[p] = v
    return table


def cut(grid, I, J):
    return tuple(tuple(grid[i][j] for j in J) for i in I)


def fourier_checks():
    table = s4()
    masses = Counter()
    # Orthogonality of the five explicit class functions.
    for a in table:
        for b in table:
            assert sum(table[a][p]*table[b][p] for p in table[a]) == 24*(a == b)
    for x in range(16):
        grid = character_grid(LABELS, x)
        Y = character_mass(grid, table)
        assert all(v >= 0 for v in Y.values())
        assert sum(v*tableaux(lam) for lam, v in Y.items()) == 1
        for b in range(1, 5):
            sets = list(combinations(range(4), b))
            moments = sum(permanent(cut(grid, I, J))**2 for I in sets for J in sets)
            observed = F(moments, (comb(4, b)*factorial(b))**2)
            assert sum(tableaux(lam, (b,))*v for lam, v in Y.items()) == observed
            assert sum(tableaux(lam)*v for lam, v in Y.items()
                       if lam[0] == b) <= comb(4, b)*observed
        for k, v in Y.items():
            masses[k] += tableaux(k)*v/16
        t4 = sum(phase(x, rectangle(LABELS, i, j, u, v))
                 for i in range(4) for u in range(4) for j in range(4) for v in range(4))
        assert t4 == sum(sum(a*b for a, b in zip(row, other))**2
                         for row in grid for other in grid)
    assert masses[4,] == F(48, factorial(4)**2)
    for p in ((1, 0, 2, 3), (1, 2, 3, 0)):
        assert sum(masses[lam]*t[p]/tableaux(lam) for lam, t in table.items()) == 0
    return dict(masses)


def path_checks():
    rng = Random(191246)
    t = 4
    centers, final = tuple(range(t)), tuple(range(t))
    branches = tuple(((i+4, 11-i), (i+8, 7-i)) for i in range(4))
    counts = Counter()
    for r in range(14):
        physical = tuple(tuple(rng.randint(-200, 200) for _ in range(12))
                         for _ in range(12))
        choices = tuple(tuple(rng.randrange(2) if r > 1 else (r*j) % 2
                              for j in range(t)) for _ in range(t))
        grid = path_grid(physical, centers, final, branches, choices)
        for k in range(2, t+1):
            for rows in permutations(centers, k):
                if rows[0] != min(rows):
                    continue
                for cols in permutations(final, k):
                    # Use the smaller of the two columns at the start for a unique direction.
                    if cols[0] > cols[-1]:
                        continue
                    edges = lift_cycle(rows, cols, centers, final, branches, choices)
                    assert len(edges) % 4 == 2*k % 4
                    assert len(set(i for i, _, _ in edges))*2 == len(edges)
                    assert len(set(j for _, j, _ in edges))*2 == len(edges)
                    for h, (a, b, sign) in enumerate(edges):
                        i, j, s = edges[h-1]
                        assert s == -sign
                        assert ((a == i and b != j) if sign > 0 else (i != a and j == b))
                    logical = sum(grid[i][cols[h]]-grid[i][cols[h-1]]
                                  for h, i in enumerate(rows))
                    original = sum(sign*physical[i][j] for i, j, sign in edges)
                    assert logical == original
                    counts[2*k, len(edges)] += 1
    assert sum(counts.values()) == 14*(36+96+72)
    return dict(sorted(counts.items()))


def smoothing_checks():
    rng = Random(121)
    total = 0
    max_steps = 0
    for size in (4, 8, 16, 32):
        for _ in range(12):
            A = rng.sample(range(size), rng.randint(1, size//2))
            delta = F(1, 3)
            T = [s for s in range(size) if sum(phase(x, s) for x in A) >= len(A)*delta]
            steps, coeff, q = density_update(size, A, T, delta)
            max_steps = max(max_steps, len(steps))
            assert min(coeff) >= 0 and sum(q) == 1
            den = sum(v*v for v in coeff)
            for s in T:
                assert sum(coeff[x]*coeff[x ^ s] for x in range(size)) >= den*delta/2
                assert overlap(q, s) >= delta*delta/8
            current = q
            for k in (1, 2, 4, 8):
                if k > 1:
                    current = convolve(current, current)
                assert sum(current) == 1
                assert sum(v > 0 for v in current) <= (2*k+1)**len(steps)
                for s in T:
                    rho = overlap(q, s)
                    assert (1-overlap(current, s))**2*(k+1)*rho <= 1-(1-rho)**(k+1)
                    total += 1
    return total, max_steps


def submatrix_checks():
    total = 0
    for b in range(1, 5):
        sets = list(combinations(range(4), b))
        for I in sets:
            for J in sets:
                original = cut(LABELS, I, J)
                deleted = tuple(tuple(x if i != j else None for j, x in enumerate(row))
                                for i, row in enumerate(original))
                assert collision(deleted) <= collision(original)
                for small in (original, deleted):
                    assert sum(permanent(character_grid(small, x))**2 for x in range(16)) == \
                        16*collision(small)
                    total += 1
    return total


def ratio_checks():
    # Exact induction premise |R-1| <= 2u for row deletions. Include zeros.
    count = 0
    u = F(1, 32)
    for x in range(16):
        grid = character_grid(LABELS, x)
        assert permanent(grid) == sum(perm_scores(grid).values())
        for rows in range(1, 5):
            for I in combinations(range(4), rows):
                for v in I:
                    keep = [i for i in I if i != v]
                    sub = cut(grid, keep, range(4))
                    den = evaluate(sub, u/4)
                    actual = evaluate(cut(grid, I, range(4)), u/4)/den
                    predicted = 1 + sum(u/4*grid[v][w]*evaluate(
                        cut(grid, keep, [j for j in range(4) if j != w]), u/4)/den
                        for w in range(4))
                    assert actual == predicted
                    assert abs(actual-1) <= 2*u
                    assert abs(actual-1-u/4*sum(grid[v])) <= 3*u*u
                    count += 1
    return count


def constants():
    delta, beta, L, k = F(1, 2**21), F(1, 2**76), 2**80, 2**65
    assert 32*beta/delta**3 == F(1, 256)
    assert beta*L/2 == 8
    assert beta/(16*(L+1)) > F(1, 2**161)
    assert (k+1)*delta**2/8 >= 2**20
    assert 12*47/delta**2 < 2**52
    u = F(1, 1024)
    assert F(127, 128)*(1-9*u)-8*u > F(97, 100)
    assert F(85, 100)**4 > F(1, 2)
    assert F(24, 100)*u > F(1, 2**13)
    assert 2**3*F(26, 100)**2 < F(82, 100)**3
    assert 4*F(1, 2**117)**2 < F(1, 2**229)
    assert F(1, 2**117)**2/2 > F(1, 2**237)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    constants()
    print("Permitted collisions, 0 means several cycles", dict(cycle_types()))
    print("Spectral masses", fourier_checks())
    print("Longer paths", path_checks())
    print("Smoothing checks and maximum update count", smoothing_checks())
    print("Full and partial squares", submatrix_checks())
    print("Matching polynomial deletion ratios", ratio_checks())
