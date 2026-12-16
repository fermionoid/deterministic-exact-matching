"""Finite internal checks of the two-vacancy search. No heavy instances by default."""
from collections import Counter
from math import comb
from random import Random

from vacancies import key, explore, indices
from audit_vacancies import run as compare

SWITCHES = [3, -2, -9, -8, -1, 2]


def example():
    """One connected binary instance, with each component switch on an 18-cycle."""
    n = 18 * len(SWITCHES)
    edges = []
    base = 0
    for j, w in enumerate(SWITCHES):
        for r in range(18):
            if r % 2 == 0:
                base |= 1 << len(edges)
            a = j * 18
            red = int((r % 2 == (w > 0)) and r // 2 < abs(w))
            edges.append((a + r, a + (r + 1) % 18, red))
    base |= 1 << len(edges)
    edges.append((n, n + 1, 0))
    edges.extend((n, 18 * j + 1, 0) for j in range(len(SWITCHES)))
    return n + 2, edges, base


def check_small():
    n, E, base = example()
    assert (n, len(E)) == (110, 115)
    assert all((u ^ v) & 1 for u, v, _ in E)
    assert len({frozenset((u, v)) for u, v, _ in E}) == len(E)
    assert key(n, E, base) == (0, 20)
    counts = Counter()
    masks = []
    for mask in range(64):
        expected = 20 + sum(SWITCHES[i] for i in indices(mask))
        x = base
        for i in indices(mask):
            x ^= ((1 << 18) - 1) << (18 * i)
        assert key(n, E, x) == (0, expected)
        counts[expected] += 1
        if expected == 7:
            masks.append(mask)
    assert counts.keys() == set(range(26)) and masks == [61]
    for d in (0, 1):
        got, table, _ = explore(n, E, base, degree=d)
        for t, x in got.items():
            assert key(n, E, x) == (0, t)
        assert counts.keys() - got.keys() == ({7} if not d else set())
        assert (len(table), sum(map(len, table.values()))) == (
            (9590, 9590) if d == 0 else (10762, 17314)
        )
    return n, len(E), len(counts), masks


def check_parameters(q):
    """Check integer bounds without instantiating the graph or its large prices."""
    L = 10 * (q + 1) ** 2
    copies = 4 * (q + 1)
    R = copies * sum(comb(L - 2, h) for h in range(q + 1))
    size = R * (L - 1) * q
    points = L * q * size // 2
    assert points == comb(L, 2) * q * q * R
    assert L > q * (q + 2) + q + 1
    assert (L - 1) * q * (size - 1) > points + size * q + q
    assert R > 2 * q + 2 and size > 4
    # Every monomial on at most q-1 of q switch coordinates misses a coordinate.
    for h in range(q):
        assert sum((-1)**i * comb(q-h, i) for i in range(q-h+1)) == 0
    return L, size


def check_cube(q, seed):
    """Sample the incidence construction symbolically. Lines are formal sums.

    The coordinates attached to lines and to individual points are separate
    symbols. Equalities checked formally continue to hold on expanding a line.
    This checks the substitutions and the intermediate vectors, not a full run
    on the large graphs or the universal quantifier over competing witnesses.
    """
    L, s = check_parameters(q)
    gen = Random(73392 + seed + q * 5000)
    # Line i=(direction, index). A point has two lines, extra exclusions, copy.
    def point(a, b, exclude=(), t=0):
        assert a[0] != b[0] and t < 4 * (q + 1)
        assert len(exclude) <= q and not {a[0], b[0]} & set(exclude)
        return (*sorted((a, b)), frozenset(exclude), t)

    def avoid(p):
        return {p[0][0], p[1][0]} | p[2]

    pool = []
    for i in range(q):
        a, b = gen.sample(range(2 * q + 3), 2)
        bans = gen.sample(range(2 * q + 3, 3 * q + 3), gen.randrange(q + 1))
        pool.append(point((a, gen.randrange(q)), (b, gen.randrange(q)), bans, i))
    damage = []
    for j in range(q):
        p = gen.choice(pool)
        if seed == 0 or (seed > 2 and gen.randrange(2)):
            damage.append((pool[j], None))
        else:
            while True:
                A = (gen.randrange(2 * q + 5), gen.randrange(q))
                if A[0] not in avoid(p) and (p, A) not in damage:
                    break
            damage.append((p, A))
    assert len(set(damage)) == q
    old = {A[0] for p, A in damage if A is not None}
    spare = set(range(L)) - old - set().union(*(avoid(p) for p, A in damage))
    D, C = gen.sample(sorted(spare), 2)
    B = [(D, j) for j in range(q)]

    def label(k, a):
        return k, a

    def helper(a, p, line):
        assert line[0] not in avoid(p)
        a[label("point", p)] -= 1
        a[label("line", line)] += 1

    target = Counter()
    for p, A in damage:
        if A is None:
            target[label("point", p)] -= 1
        else:
            helper(target, p, A)

    for J in range(1, 1 << q):
        actual = Counter()
        now = []
        later = []
        holes = []
        W = []
        for j, (p, A) in enumerate(damage):
            if J >> j & 1:
                actual[label("line", B[j])] -= 1
                now.append((p, B[j]))
                if A is not None:
                    a = point(B[j], (C, j))
                    later.append((a, A))
                    actual[label("point", a)] += 1
            else:
                if A is None:
                    actual[label("point", p)] -= 1
                    holes.append(p)
                else:
                    now.append((p, A))
                u = point(B[j], (C, j), old)
                W.append(u)
                actual[label("point", u)] -= 1
        assert len(now) <= q
        assert len(set(now + later)) == len(now) + len(later)
        for p, A in now:
            helper(actual, p, A)
        if not later:
            a = point(B[next(indices(J))], (C, 0))
            actual[label("point", a)] += 1
        X = [x for x, _ in later] if later else [a]
        pending = [A for p, A in now if A[0] != D]
        # Check the charge formula in each remaining step of the schedule.
        def check():
            reference = Counter()
            for p, A in damage:
                reference[label("point", p)] -= 1
            for u in W:
                reference[label("point", u)] -= 1
                assert old | {D, C} <= avoid(u)
            for x in X:
                reference[label("point", x)] += 1
                assert x not in W and all(x != p for p, _ in damage)
            for line in pending:
                reference[label("line", line)] += 1
            assert actual == reference
            assert len(pending) <= q and len(W) + q <= 2*q

        while W:
            check()
            u = W.pop()
            actual[label("point", u)] += 1
        if later:
            for x, line in later:
                check()
                helper(actual, x, line)
                X.remove(x)
                pending.append(line)
        else:
            check()
            actual[label("point", a)] -= 1
        assert actual == target
        change = -len(holes) - s * J.bit_count() + len(later) + len(now) + len(later)
        assert change == sum(1 if A else -1 for _, A in damage) - (s-2) * J.bit_count()
        assert (s-2) * J.bit_count() > 2
    return (1 << q) - 1


def check_symbolic(max_q=6, seeds=12):
    for q in range(1, 33):
        check_parameters(q)
    return sum(check_cube(q, seed) for q in range(1, max_q + 1) for seed in range(seeds))


if __name__ == "__main__":
    print("vertices, edges, counts, unique mask:", check_small())
    print("symbolic schedules:", check_symbolic())
    print("sample comparison:", compare("a:1-general_10_33_2", 0, 8))
