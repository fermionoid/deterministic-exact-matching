"""Exhaustive small cases and reproducible random checks for bip_prime.py."""
from collections import Counter
from itertools import product
from random import Random

from bip_prime import residues

rng = Random(261215)
counts = Counter()


def check(n, edges, q, budgets):
    counts["graphs"] += 1
    by_left = [[i for i, (x, _, _) in enumerate(edges) if x == u] for u in range(n)]
    expected = set()
    def visit(u, busy, weight):
        if u == n:
            expected.add(weight % q)
            counts["perfect"] += 1
            return
        for i in by_left[u]:
            _, y, w = edges[i]
            if y not in busy:
                visit(u + 1, busy | {y}, weight + w)
    visit(0, set(), 0)
    if not expected:
        counts["no_pm"] += 1
    for b in budgets:
        answer = residues(n, edges, q, b)
        counts["calls"] += 1
        if answer is None:
            assert b < n
            counts["unknown"] += 1
            continue
        assert set(answer) == expected, (n, q, b, edges, expected, answer)
        counts["full" if len(expected) == q else "proper"] += 1
        for k, ids in answer.items():
            assert len(ids) == n
            assert all(0 <= i < len(edges) for i in ids)
            assert {edges[i][0] for i in ids} == set(range(n))
            assert {edges[i][1] for i in ids} == set(range(n))
            assert sum(edges[i][2] for i in ids) % q == k
            counts["witness"] += 1


if __name__ == "__main__":
    check(0, [], 3, [0])
    for t in product(range(3), repeat=9):
        e = [(i // 3, i % 3, w-1) for i, w in enumerate(t) if w]
        check(3, e, 3, [0, 3])
    print("exhaustive", counts, flush=True)
    counts.clear()
    for trial in range(3000):
        n = rng.randrange(1, 9)
        q = rng.choice((1, 2, 3, 4, 5, 7, 9, 11, 19))
        index = list(range(n))
        rng.shuffle(index)
        e = [(i, index[i], rng.randrange(-10, 10)) for i in range(n) if trial % 5]
        e += [(rng.randrange(n), rng.randrange(n), rng.randrange(-2**120, 2**120))
              for _ in range(rng.randrange(1, 3*n+4))]
        rng.shuffle(e)
        check(n, e, q, [0, 1, n])
    print("random", counts, flush=True)
    counts.clear()
    for trial in range(1200):
        n = rng.randrange(3, 10)
        q = rng.choice((3, 5, 7, 11, 17))
        r = rng.choice((1, 2))
        group = [rng.randrange(3) for _ in range(n)]
        pi = [rng.randrange(q) for _ in range(n)]
        e = [(i, i, 0) for i in range(n)]
        for i, j in product(range(n), repeat=2):
            if i == j or rng.random() > 0.36:
                continue
            if i < r or j < r or group[i] < group[j]:
                e.append((i, j, rng.randrange(q)))
            elif group[i] == group[j]:
                e.append((i, j, pi[j] - pi[i]))
        check(n, e, q, [0, 1, n])
    print("pinned", counts)
