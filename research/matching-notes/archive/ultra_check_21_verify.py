"""Independent raw graph checks, no use of alternating-path search or graph libraries.

Run with python3 -B ultra_check_21_verify.py [10 12 ...].
This enumerates simple paths and simple cycles, so it is intended for small cases.
"""
from collections import Counter
import sys


def build(n):
    assert n >= 10 and n % 2 == 0
    L, p, q, r = range(n - 4, n)
    M = n + 1
    graph = [{} for _ in range(2*n)]
    def add(u, v, cost, tag=0):
        assert u != v and v not in graph[u]
        graph[u][v] = graph[v][u] = (cost, tag)
    def A(i, j):
        add(2*i, 2*j, M)
    def B(i, j):
        add(2*i + 1, 2*j + 1, M, int((i, j) == (1, 2)))
    for u in range(2*n):
        add(u, (u+1) % (2*n), M + 1 if u % 2 else -M, int(u == 1))
    A(0, 2)
    A(1, p)
    A(1, r)
    B(0, 1)
    B(1, 2)
    B(2, 4)
    B(L, r)
    for k in range(4, L+1, 2):
        A(k-1, k)
        B(k-1, k+2)
    assert sum(len(row) for row in graph) == 2*(3*n+1)
    return graph


def brute(n):
    graph = build(n)
    N = len(graph)
    inf = 10**15
    dist = [[inf]*N for _ in range(N)]
    costs = Counter()
    nc = 0
    npaths = 0
    for s in range(N):
        def extend(x, mask, w, labels, size, first):
            nonlocal nc, npaths
            if size > 1:
                npaths += 1
                if w < dist[s][x]:
                    dist[s][x] = w
            for y, (c, t) in graph[x].items():
                if mask >> y & 1:
                    # Each cycle once, from its smallest vertex and via its smaller neighbor.
                    if y == s and size >= 3 and first < x and not mask & ((1<<s)-1):
                        nc += 1
                        costs[w+c, labels+t] += 1
                    continue
                extend(y, mask | 1<<y, w+c, labels+t, size+1, first if size > 1 else y)
        extend(s, 1<<s, 0, 0, 1, None)
    small = min(w for w, t in costs)
    odd = sorted((w, cnt) for (w, t), cnt in costs.items() if t%2)
    assert small == 1 and odd[0] == (n, 1)
    assert sum(graph[i][(i+1)%N][0] for i in range(N)) == n
    assert sum(graph[i][(i+1)%N][1] for i in range(N)) == 1
    good = []
    for s in range(N):
        w = 0
        good.append([])
        for length in range(1, N):
            x, y = (s+length-1)%N, (s+length)%N
            w += graph[x][y][0]
            assert dist[s][y] == dist[y][s] <= w
            if length == 1 or dist[s][y] == w:
                good[s].append(length)
                assert length == 1 or (s%2 == 0 and (length == 3 or (s == 0 and length == 5)))
    best = N
    for s in range(N):
        d = [0]+[N]*N
        for u in range(N):
            for length in good[(s+u)%N]:
                if u+length<=N:
                    d[u+length] = min(d[u+length], 1+d[u])
        best = min(best, d[N])
    assert best == n
    print('n', n, 'oriented paths', npaths, 'cycles', nc, 'min', small,
          'two lowest odd levels with counts', odd[:2], 'segments', best)
    print('nontrivial geodesic arcs (start vertex, edge count)',
          [(s, k) for s, row in enumerate(good) for k in row if k>1])


if __name__ == '__main__':
    for n in map(int, sys.argv[1:] or [10, 12]):
        brute(n)
