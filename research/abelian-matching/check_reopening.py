"""Enumerate two boundary examples for the reopening lemma.

The Petersen example is from the repository's holes.md. The upper triangular
family exercises explicit sets of totals rather than a bound on state count.
"""

from functools import lru_cache


def totals(n, edges, deleted=()):
    adj = [[] for _ in range(n)]
    for i, j, cost in edges:
        adj[i].append((j, cost))
        adj[j].append((i, cost))

    @lru_cache(None)
    def solve(mask):
        if not mask:
            return {0}
        first = mask & -mask
        rest = mask ^ first
        return {
            cost + sub
            for j, cost in adj[first.bit_length() - 1]
            if rest & (1 << j)
            for sub in solve(rest ^ (1 << j))
        }

    mask = (1 << n) - 1
    for i in deleted:
        mask &= ~(1 << i)
    return solve(mask)


def petersen():
    edges = [(i, (i + 1) % 5, 1) for i in range(5)]
    edges.extend((5 + i, 5 + (i + 2) % 5, 0) for i in range(5))
    edges.extend((i, i + 5, 0) for i in range(5))
    full = {s % 2 for s in totals(10, edges)}
    reduced = {s % 2 for s in totals(10, edges, (0, 2))}
    assert full == {0} and reduced == {0, 1}
    print("Petersen", sorted(full), sorted(reduced))


def triangular(m):
    edges = [(i, m + i, 0) for i in range(m)]
    for i in range(m):
        for j in range(i + 1, m):
            edges.append((i, m + j, 1 << (len(edges) - m)))
    assert totals(2 * m, edges) == {0}
    edges.extend([(2 * m, m - 1, 0), (2 * m + 1, m, 0)])
    recovered = totals(2 * m + 2, edges)
    assert len(recovered) == 1 << (m - 2)
    return len(recovered)


if __name__ == "__main__":
    petersen()
    print("triangular", [triangular(m) for m in range(2, 11)])
