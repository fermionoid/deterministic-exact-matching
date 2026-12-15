"""Finite calculations for beyond-two.md. Pure Python, small groups only.

The argument uses general abelian groups. The calculations here use
integers on paths and bit vectors under xor for character experiments.
"""
from collections import Counter
from fractions import Fraction
from itertools import permutations
from math import factorial


def phase(x, s):
    return (-1)**((x & s).bit_count())


def character_grid(labels, x):
    return tuple(tuple(phase(x, s) if s is not None else 0 for s in row)
                 for row in labels)


def rectangle(labels, i, j, u, v):
    return labels[i][j] ^ labels[i][v] ^ labels[u][v] ^ labels[u][j]


def path_grid(physical, rows, cols, branches, choices):
    """Return the table of alternating sums down the selected paths.

    branches[i][h] is a private (leaf row, branch column) pair.
    choices[i][j] is its local index h, or None for a missing edge.
    """
    rr = list(rows) + [u for options in branches for u, _ in options]
    cc = list(cols) + [v for options in branches for _, v in options]
    if len(set(rr)) != len(rr) or len(set(cc)) != len(cc):
        raise ValueError("private vertices must be distinct from each other and endpoints")
    if not (len(rows) == len(choices) == len(branches)) or any(
            len(a) != len(cols) for a in choices):
        raise ValueError("inconsistent sizes")
    out = []
    for i, tags in enumerate(choices):
        line = []
        for j, tag in enumerate(tags):
            if tag is None:
                line.append(None)
                continue
            if not 0 <= tag < len(branches[i]):
                raise ValueError("invalid branch number")
            u, v = branches[i][tag]
            x, y, z = physical[rows[i]][v], physical[u][v], physical[u][cols[j]]
            if None in (x, y, z):
                raise ValueError("missing physical edge")
            line.append(x-y+z)
        out.append(tuple(line))
    return tuple(out)


def lift_cycle(row_cycle, column_cycle, rows, cols, branches, choices):
    """Oriented physical edge list with sign after cancelling common prefixes.

    For each i in row_cycle the positive edge leads to column_cycle[i's position]
    and the negative edge comes from the preceding column in column_cycle.
    """
    q = len(row_cycle)
    if q < 2 or len(column_cycle) != q or len(set(row_cycle)) != q or len(set(column_cycle)) != q:
        raise ValueError("a simple cycle needs equally many distinct rows and columns")
    out = []
    for h, i in enumerate(row_cycle):
        p, j = column_cycle[h-1], column_cycle[h]
        a, b = choices[i][p], choices[i][j]
        if a is None or b is None:
            raise ValueError("cycle uses a missing edge")
        u, v = branches[i][a]
        y, z = branches[i][b]
        out.append((u, cols[p], -1))
        if a != b:
            out.extend([(u, v, 1), (rows[i], v, -1),
                        (rows[i], z, 1), (y, z, -1)])
        out.append((y, cols[j], 1))
    return tuple(out)


def group_size(size):
    if size <= 0 or size & (size-1):
        raise ValueError("expected a power of two")
    return range(size)


def density_update(size, subset, targets, delta):
    """Exact Riesz iteration for a small binary group. Return Fourier data."""
    points = group_size(size)
    A, S = set(subset), tuple(targets)
    if (not A or not 0 < delta <= 1 or
            any(i not in points for i in list(A)+list(S))):
        raise ValueError("invalid density or group elements")
    delta = Fraction(delta)
    for s in S:
        if sum(phase(x, s) for x in A) < delta*len(A):
            raise ValueError("insufficient conditional bias")
    # Keep numerators of h=the positive square root up to a common scale.
    theta = delta/6
    h = [1]*size
    steps = []
    while True:
        mass = sum(y*y for y in h)
        t = next((s for s in S if
                  sum(phase(x, s)*h[x]**2 for x in points) < delta*mass/2), None)
        if t is None:
            break
        h = [h[x]*(theta.denominator + theta.numerator*phase(x, t)) for x in points]
        steps.append(t)
    coeff = [sum(h[x]*phase(x, v) for x in points) for v in points]
    q = tuple(Fraction(a*a, size*mass) for a in coeff)
    return steps, coeff, q


def convolve(p, q):
    points = group_size(len(p))
    if len(q) != len(p):
        raise ValueError("different group sizes")
    return tuple(sum(p[x]*q[x ^ y] for x in points) for y in points)


def overlap(q, s):
    return sum(min(p, q[v ^ s]) for v, p in enumerate(q))


def collision(labels):
    """Number of equal-sum ordered pairs on a possibly incomplete square."""
    hist = Counter()
    for perm in permutations(range(len(labels))):
        s = 0
        for i, j in enumerate(perm):
            if labels[i][j] is None:
                break
            s ^= labels[i][j]
        else:
            hist[s] += 1
    return sum(x*x for x in hist.values())


def matching_counts(grid):
    """Signed total by cardinality, including the empty matching."""
    states = {0: 1}
    for row in grid:
        nxt = Counter(states)
        for used, v in states.items():
            for j, value in enumerate(row):
                if value and not used >> j & 1:
                    nxt[used | (1 << j)] += value*v
        states = nxt
    out = [0]*(len(grid)+1)
    for used, v in states.items():
        out[used.bit_count()] += v
    return tuple(out)


def permanent(grid):
    return matching_counts(grid)[-1]


def evaluate(grid, activity):
    f = Fraction(activity)
    y = Fraction()
    for v in reversed(matching_counts(grid)):
        y = y*f + v
    return y


def perm_scores(grid):
    out = {}
    for p in permutations(range(len(grid))):
        prod = 1
        for i, j in enumerate(p):
            prod *= grid[i][j]
        out[p] = prod
    return out


def character_mass(grid, char_table):
    """Direct quadratic forms on the regular representation."""
    scores = perm_scores(grid)
    den = factorial(len(grid))**2
    result = Counter()
    for a, x in scores.items():
        for b, y in scores.items():
            relative = tuple(b.index(j) for j in a)
            for lam, values in char_table.items():
                result[lam] += x*y*values[relative]
    return {k: Fraction(v, den) for k, v in result.items()}
