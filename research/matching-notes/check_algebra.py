"""A failed terminal-path argument and the signed Pfaffian derivative test.

Run with assertions enabled. All inputs are built locally.
"""


def terminal_paths():
    """Search all simple alternating terminal paths and compute exact projected ranks."""
    from fractions import Fraction
    from itertools import permutations

    # Physical edge i -> j joins i to n + j. Attach two terminals per observed pair.
    n = 4
    F = (0, 3)
    arc = [(0, 1), (1, 2), (2, 0), (2, 1), (3, 2), (1, 3), (0, 3), (3, 0)]
    M = [(i, i + n) for i in range(n)]
    X = [x for i in F for x in (i, i + n)]
    art = [(2 * n + i, x) for i, x in enumerate(X)]
    N = 2 * n + len(X)
    edges = M + [(i, j + n) for i, j in arc] + art
    special = (1, n + 2)

    def e(u, v):
        return tuple(sorted((u, v)))

    adj = [[] for _ in range(N)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)

    def extend(path):
        u = path[-1]
        if u >= 2 * n and len(path) > 1:
            yield path
            return
        for v in adj[u]:
            if v not in path and (e(u, v) in M) == (len(path) % 2 == 0):
                yield from extend(path + [v])

    paths = [
        path for i in range(2 * n, N) for path in extend([i]) if path[0] < path[-1]
    ]
    used = {e(i, j) for path in paths for i, j in zip(path, path[1:])}
    assert len(paths) == 6 and special not in used
    cycle = [0, 1 + n, 1, 2 + n, 2, n, 0]
    assert all(
        e(u, v) in edges and (e(u, v) in M) == bool(i % 2)
        for i, (u, v) in enumerate(zip(cycle, cycle[1:]))
    )
    assert len(set(u % n for u in cycle) & set(F)) == 1
    perms = [
        perm
        for perm in permutations(range(n))
        if all((i, n + j) in edges for i, j in enumerate(perm))
    ]
    assert all(any(perm[i] == j for perm in perms) for i, j in arc)
    print("PMs", len(perms), "artificial paths", paths, "cycle", cycle)

    def rref(A):
        A = [[Fraction(x) for x in r] for r in A]
        i = 0
        for j in range(len(A[0])):
            h = next((h for h in range(i, len(A)) if A[h][j]), None)
            if h is None:
                continue
            A[h], A[i] = A[i], A[h]
            A[i] = [x / A[i][j] for x in A[i]]
            for h in range(len(A)):
                if h != i and A[h][j]:
                    A[h] = [x - A[h][j] * y for x, y in zip(A[h], A[i])]
            i += 1
            if i == len(A):
                break
        return i, A

    K = [[0] * (2 * n) for _ in range(2 * n)]
    for w, (u, v) in enumerate(edges[: -len(art)], 2):
        K[u][v] = w
        K[v][u] = -w
    assert rref(K)[0] == 2 * n
    G = [
        r[2 * n :]
        for r in rref([row + [-int(i == j) for j in X] for i, row in enumerate(K)])[1]
    ]
    G.extend([[int(i == j) for j in X] for i in X])
    C = [x + y for x, y in zip(G[special[0]], G[special[1]])]
    bad = []
    for i, j in edges:
        if rref([G[i], G[j], C])[0] < 3:
            bad.append((i, j))
    assert bad == [special] and special not in used
    print("dependent pairs on edges mod C", bad, "C", list(map(str, C)))
    print("all path edges project to independent pairs")


def signed_edges():
    """Compare the edge sum with a dual-number Pfaffian over four prime fields."""
    from functools import lru_cache
    from random import Random

    rng = Random(302)

    def inv(K):
        n = len(K)
        A = [r + [int(i == j) for j in range(n)] for i, r in enumerate(K)]
        for i in range(n):
            j = next(h for h in range(i, n) if A[h][i])
            A[i], A[j] = A[j], A[i]
            f = pow(A[i][i], -1, p)
            A[i] = [f * x % p for x in A[i]]
            for h in range(n):
                if h != i:
                    A[h] = [(x - A[h][i] * y) % p for x, y in zip(A[h], A[i])]
        return [row[n:] for row in A]

    def det(x, y):
        return x[0] * y[1] - x[1] * y[0]

    def trial(j, eta):
        # The first 2j vertices carry the chosen cycle. eta=0 isolates it.
        n = 2 * j + 4
        E = []

        def edge(u, v, w, fac=1):
            a = rng.randrange(1, p) * fac % p
            if rng.randrange(2):
                E.append((u, v, w, a))
                return a
            E.append((v, u, w, a))
            return -a

        U = 1
        for i in range(n // 2):
            x = edge(2 * i, 2 * i + 1, 0)
            if i < j:
                U = U * x % p
            if i == 0:
                x0 = x
        V = -1
        for i in range(j):
            V = V * edge(2 * i + 1, (2 * i + 2) % (2 * j), int(i == 0)) % p
        for _ in range(3 * n):
            u, v = rng.sample(range(n), 2)
            edge(u, v, rng.randrange(p), eta)
        K = [[0] * n for _ in range(n)]
        dK = [[0] * n for _ in range(n)]
        for u, v, w, x in E:
            K[u][v] += x
            K[v][u] -= x
            dK[u][v] += w * x
            dK[v][u] -= w * x
        K = [[x % p for x in row] for row in K]

        @lru_cache(None)
        def pf(mask):
            if not mask:
                return 1, 0
            i = (mask & -mask).bit_length() - 1
            mask ^= 1 << i
            a = b = 0
            for h in range(i + 1, n):
                if (mask >> h) & 1:
                    sign = (-1) ** ((mask & ((1 << h) - 1)).bit_count() & 1)
                    c, d = pf(mask ^ (1 << h))
                    a += sign * K[i][h] * c
                    b += sign * (K[i][h] * d + dK[i][h] * c)
            return a % p, b % p

        mask = (1 << n) - 1
        f, df = pf(mask)
        if not f:
            return False
        g, dg = pf(mask ^ 3)
        # Differentiate the Pfaffian minor ratio with dual numbers.
        derivative = (dg * f - g * df) * pow(f, -2, p) % p
        Z = [[-v % p for v in row[:2]] for row in inv(K)]
        assert Z[0][1] == g * pow(f, -1, p) % p
        a, b, c = [rng.randrange(p) for _ in range(3)]
        H = [[a, b], [c, -a]]
        Y = [[rng.randrange(p), rng.randrange(p)] for _ in range(n)]
        for i in range(2):
            Y[i] = [-sum(H[i][k] * Z[k][h] for k in range(2)) % p for h in range(2)]
        val = (
            sum(
                x * (w * det(Z[u], Z[v]) + det(Y[u], Z[v]) + det(Z[u], Y[v]))
                for u, v, w, x in E
            )
            % p
        )
        assert val == -derivative % p
        if not eta:
            assert val == U * pow(x0, -1, p) * V * pow(U + V, -2, p) % p and val
            assert all(not any(r) for r in Z[2 * j :])
        return True

    for p in (3, 5, 7, 19):
        for j in (1, 2, 3, 4):
            for eta in (0, 1, 2):
                good = 0
                for _ in range(1000):
                    good += trial(j, eta)
                    if good == 20:
                        break
                assert good == 20, (p, j, eta, good)
        print("field", p, "signed edge sums 240, including 80 cycle-only tests")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Please run without -O")
    terminal_paths()
    signed_edges()
