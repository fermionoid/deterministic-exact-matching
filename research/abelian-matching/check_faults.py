"""Brute-force certificate and important-set recursion with arc failures.
For speed use independent rank labels over F2, small graphs and p close to actual.
"""

import itertools
import random
import sys
from collections import Counter

rd = random.Random(1082)
C = Counter()


def rank(vs):
    b = {}
    for v in vs:
        while v:
            i = v.bit_length()
            if i not in b:
                b[i] = v
                break
            v ^= b[i]
    return len(b)


def trial():
    n = rd.randint(2, 5)
    m = rd.randint(2, 5)
    d = rd.randrange(3)
    E = [(i, j) for i in range(n) for j in range(1, n) if i != j and rd.random() < 0.38]
    l = len(E)
    E.extend((rd.randrange(n), n + i) for i in range(m))
    k = rd.randint(1, 3)
    labels = [rd.randrange(2**k) for _ in range(m)]
    h = rank(labels)
    P = (d + 2) * h + d + 1
    costs = []
    for U in range(1, 1 << (n + m), 2):
        r = rank(labels[i] for i in range(m) if U >> (n + i) & 1)
        cut = sum(
            1 << i for i, (x, y) in enumerate(E) if U >> x & 1 and not (U >> y & 1)
        )
        costs.append((U, r * (d + 2), cut))

    def reachable(A):
        B = 1
        while 1:
            Z = B
            for i, (x, y) in enumerate(E):
                if A >> i & 1 and B >> x & 1:
                    B |= 1 << y
            if Z == B:
                return B

    allmask = (1 << len(E)) - 1
    wanted = set()
    for size in range(d + 1):
        for F in itertools.combinations(range(l), size):
            U = reachable(allmask - sum(1 << i for i in F))
            I = [i for i in range(m) if U >> (n + i) & 1]
            v = rank(labels[i] for i in I)
            for i in I:
                if rank(labels[j] for j in I if j != i) < v:
                    wanted.add(i)
            C["faults"] += 1
    got = set()
    nodes = 0

    def visit(A, B, p):
        nonlocal nodes
        nodes += 1
        best = 10**6
        T = 0
        for U, v, F in costs:
            if U & B != B:
                continue
            c = v + (F & A).bit_count()
            if c < best:
                T = U
                best = c
            elif c == best:
                T |= U
        if best > p:
            return
        assert any(U == T and v + (F & A).bit_count() == best for U, v, F in costs)
        for i, (x, y) in enumerate(E):
            if (A >> i & T >> x) & 1 and not T >> y & 1:
                if i >= l:
                    got.add(i - l)
                visit(A ^ (1 << i), B, p - 1)
                visit(A, B | (1 << y), p)
                break

    visit(allmask, 1, P)
    assert nodes <= 1 << (2 * P + 2)
    assert wanted <= got, (n, m, d, E, labels, wanted, got)
    C["cases"] += 1
    C["marked"] += len(got)
    C["essential"] += len(wanted)
    C["nodes"] += nodes
    C["unmarked"] += m - len(got)
    if got != wanted:
        C["loose"] += 1


if __name__ == "__main__":
    for _ in range(int(sys.argv[1]) if len(sys.argv) > 1 else 100):
        trial()
    print(sorted(C.items()))
