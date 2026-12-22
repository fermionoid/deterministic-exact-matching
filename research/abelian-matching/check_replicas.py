"""Exact signs, coefficients, Cramer pivots and repeated physical edges in a minor."""

import itertools
import random
import sys
from collections import Counter

rd = random.Random(1081)
C = Counter()


def sign(p):
    return (-1) ** sum(x > y for i, x in enumerate(p) for y in p[i + 1 :])


def instances(m, d, q):
    A = []
    for i in range(m):
        A.append([(i, rd.randrange(q))])
        for _ in range(rd.randint(1, 3)):
            A[-1].append((rd.randrange(m + d), rd.randrange(q)))
    return A


def term(A, m, d, q, slot, j):
    f, h = divmod(slot, q)
    cols = list(range(m))
    s = 1
    if j < m:
        cols[j] = m + f
        s = -1
    elif j != m + f:
        return
    return s * sign(cols), tuple(sorted(cols)), h


def expansion(A, m, d, q, slots, js):
    parts = []
    for perm in itertools.permutations(range(len(slots))):
        ts = []
        s = sign(perm)
        for r, j in enumerate(js):
            t = term(A, m, d, q, slots[perm[r]], j)
            if t is None:
                break
            s *= t[0]
            ts.append(t[1:])
        else:
            parts.append((s, ts))
    return parts


def direct(A, q, parts):
    p = Counter()
    for s, ts in parts:
        poly = Counter({(): s})
        for cols, g in ts:
            h = Counter()
            for code in itertools.product(*(range(len(z)) for z in A)):
                cs = [a[i][0] for a, i in zip(A, code)]
                if tuple(sorted(cs)) != cols:
                    continue
                if sum(a[i][1] for a, i in zip(A, code)) % q != g:
                    continue
                t = sign(cs)
                for key, v in poly.items():
                    h[tuple(sorted(key + tuple(enumerate(code))))] += v * t
            poly = h
        p.update(poly)
    return sum(x * x for x in p.values()), p


def paired(A, q, tests):
    n = len(tests)
    p = n // 2
    tab = Counter({((0,) * n, (0,) * n): 1})
    allowed = tuple(sum(1 << j for j in cols) for cols, g in tests)
    need = tuple(g for cols, g in tests)
    for row in A:
        tmp = Counter()
        for (used, values), weight in tab.items():
            if not weight:
                continue
            options = [
                [
                    i
                    for i, (j, t) in enumerate(row)
                    if (mask & (1 << j)) and not (old & (1 << j))
                ]
                for mask, old in zip(allowed, used)
            ]
            for left in itertools.product(*options[:p]):
                for right in set(itertools.permutations(left)):
                    if any(i not in op for i, op in zip(right, options[p:])):
                        continue
                    u = []
                    h = []
                    f = 0
                    for i, k, g in zip(left + right, used, values):
                        j, v = row[i]
                        f += (k >> (j + 1)).bit_count()
                        u.append(k + (1 << j))
                        h.append((g + v) % q)
                    tmp[tuple(u), tuple(h)] += weight * (-1) ** f
        tab = tmp
    return tab[allowed, need]


def run():
    m = rd.randint(1, 4)
    d = rd.randint(1, 3)
    q = rd.randint(2, 4)
    A = instances(m, d, q)
    p = rd.randint(1, min(3, m + d, d * q))
    slots = rd.sample(range(d * q), p)
    js = rd.sample(range(m + d), p)
    T = expansion(A, m, d, q, slots, js)
    if not T:
        return
    ans, P = direct(A, q, T)
    got = 0
    absolute = 0
    for s, U in T:
        for t, V in T:
            b = paired(A, q, U + V)
            got += s * t * b
            absolute += abs(b)
    assert got == ans, (m, d, q, A, slots, js, ans, got)
    C["tested"] += 1
    C["order_" + str(p)] += 1
    if ans:
        C["nonzero"] += 1
    if absolute > ans:
        C["cancel_between_products"] += 1
    if max(map(abs, P.values()), default=0) > 1:
        C["multiplicity"] += 1
    if any(len(set(a)) < len(a) for a in A):
        C["identical_parallel"] += 1


if __name__ == "__main__":
    for _ in range(int(sys.argv[1]) if len(sys.argv) > 1 else 100):
        run()
    print(sorted(C.items()))
