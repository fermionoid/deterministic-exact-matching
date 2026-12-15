"""Deterministic graphs for the general Exact Matching decision test.

The command-line examples are literal red and blue graphs. Some are generated
from short weighted descriptions by replacing each edge with an odd path.
"""

from random import Random


def lift(n, arcs, padding=0):
    """Encode signed weights as a shift of the red count on disjoint paths."""
    edges = []
    shift = 0
    N = n
    for u, v, d in arcs:
        q = max(0, -d, d - 1) + (padding if not d else 0)
        path = [u] + list(range(N, N + 2 * q)) + [v]
        N += 2 * q
        shift += max(0, -d)
        for i, (a, b) in enumerate(zip(path, path[1:])):
            red = int((d > 0 and not i % 2 and i // 2 < d) or (d < 0 and i % 2 and i // 2 < -d))
            edges.append((a, b, red))
    return N, tuple(edges), shift


BOARD = (
    (0, None, -5, -1, None, -1, None),
    (-1, 0, 2, None, 2, None, None),
    (3, 3, 0, -5, -1, -1, -5),
    (3, -5, 3, 0, -1, 3, -5),
    (None, -5, 3, -1, 0, None, None),
    (-5, 3, None, None, 3, 0, -5),
    (None, None, -5, -1, -5, None, 0),
)


def board_graph(board):
    return [
        (i, j + len(board), w)
        for i, r in enumerate(board)
        for j, w in enumerate(r)
        if w is not None
    ]


def rare():
    n, E, k = lift(14, board_graph(BOARD), 4)
    return dict(n=n, edges=E, r=k)


def triple_blocks(q=4):
    n = q * 3
    return [[0 if i == j else 6 if i // 3 == j // 3 else 1 for j in range(n)] for i in range(n)]


def petstar(m=6):
    E = []
    for a in range(m):
        z = 9 * a
        for i in range(5):
            for x, y, r in [(i, (i + 1) % 5, 1), (i, i + 5, 0), (5 + i, 5 + (i + 2) % 5, 0)]:
                if y == 9 or x == 9:
                    v = z + x + y - 9
                    for b in range(m):
                        E.append((v, 9 * m + b, 0))
                else:
                    E.append((z + x, z + y, r))
    return dict(n=10 * m, r=m - 1 + (m % 2), edges=E)


def pet(m=6, connect=False):
    edges = []
    for j in range(m):
        p = j * 10
        for i in range(5):
            edges.extend(
                [
                    (p + i, p + (i + 1) % 5, 1),
                    (p + i, p + 5 + i, 0),
                    (p + 5 + i, p + 5 + (i + 2) % 5, 0),
                ]
            )
    if connect:
        for j in range(m - 1):
            p = j * 10
            edges.remove((p + 1, p + 6, 0))
            edges.remove((p + 10, p + 15, 0))
            edges.extend([(p + 1, p + 10, 0), (p + 6, p + 15, 0)])
    return dict(n=m * 10, edges=edges, r=m - (m % 2 == 0))


def grid(m=3):
    n = m * m
    d = n - 2
    E = []
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            if i // m == j // m:
                w = 0
            elif i % m == j % m:
                w = 1
            else:
                continue
            E.extend([(i, j + n, w), (i, j + n, w + d)])
    return 2 * n, E, 1 + (n // 2) * d


def stacked(i):
    n, E, t = grid(3)
    D = [47, 52, 61, 48, 46, 54, 58, 60][i // 6]
    r = Random([0, 1, 3, 4, 5, 7][i % 6])
    p = r.sample(range(n), n)
    extra = [(x, y, w + D) for x, y, w in E]
    return n, [(p[x], p[y], w) for x, y, w in E + extra], t + 4 * D


def digit_grid(i, rows=3, cols=4):
    # Rows and columns of the assignment graph both use the same rectangular grid.
    # Candidate edges change exactly one coordinate. Assign a bit only for
    # changing the first coordinate, then hide it behind independent higher digits.
    r = Random(414590 + i)
    n = rows * cols
    q = n - 2
    s = n // 2
    t0 = 1 + q * s
    H = max(t0, n * (q + 1) - t0) + 2 + r.randrange(6)
    E = []
    for a in range(n):
        for b in range(n):
            if a == b:
                continue
            if a // cols == b // cols:
                z = 0
            elif a % cols == b % cols:
                z = 1
            else:
                continue
            E.append((a, n + b, z + r.randrange(2) * q + r.randrange(2) * H))
    p = r.sample(range(2 * n), 2 * n)
    r.shuffle(E)
    return 2 * n, [(p[x], p[y], w) for x, y, w in E], t0 + H * s, (q, H)


def flip_digits(i, cols=3):
    r = Random(98277 + i)
    n = 3 * cols
    q = n - 2
    s = n // 2
    target_low = 1 + q * s
    high = max(target_low, n * (q + 1) - target_low) + 1 + r.randrange(5)
    edges = []
    for a in range(n):
        for b in range(n):
            if a == b:
                continue
            if a // cols == b // cols:
                z = 0
            elif a % cols == b % cols:
                z = 1
            else:
                continue
            shift = r.randrange(2)
            edges.extend(((a, n + b, z + q * shift), (a, n + b, z + high + q * (1 - shift))))
    p = r.sample(range(2 * n), 2 * n)
    r.shuffle(edges)
    return 2 * n, [(p[x], p[y], w) for x, y, w in edges], target_low + high * s, (q, high)


def shifted(i, cols=3):
    # Add costs at the vertices. Every perfect matching pays each shift once.
    # An algorithm should be able to forget these even if the input has
    # already encoded the prices in paths.
    n, E, t, info = flip_digits([0, 3, 5, 9][i % 4], cols)
    r = Random(41077 + i)
    p = [r.randrange(4 + i % 3 * 6) for u in range(n)]
    return n, [(a, b, v + p[a] + p[b]) for a, b, v in E], t + sum(p), info


def ring(family, i):
    r = Random(804201 + i)
    n = r.randint(13, 43)
    z = r.randint(1, 3)
    a = r.randint(2, n - z - 1)
    multiplicity = 1 if family in ("order", "simple") else r.choice([2, 2, 3])
    if family == "circles":
        n = r.randint(7, 21)
        z = r.choice([1, 1, 2])
        a = r.randint(2, n - z - 1)
    if family == "blow":
        n = r.randint(7, 17)
        z = 1
        a = r.randint(2, n - 2)
    m = n * multiplicity
    allowed = [
        t
        for t in range(4, min(n // z + 1, m - 1))
        if (t * a - 1) // n + 1 > (a + z) * t // n and (t * a - 1) // n >= 1
    ]
    if not allowed:
        return None
    t = r.choice(allowed)
    # Every perfect matching must have total column displacement 0 modulo n.
    assert (-t * a) % n > z * t
    E = []
    for x in range(m):
        for y in range(m):
            residue = (y - x) % n
            if residue == 0 or a <= residue <= a + z:
                choose = family != "blow" or x == y or r.random() < 0.85
                if choose:
                    E.append((x, m + y, int(residue != 0)))
    if family != "simple":
        p = r.sample(range(2 * m), 2 * m)
        E = [(p[x], p[y], z) for x, y, z in E]
        r.shuffle(E)
    return 2 * m, E, t, (n, multiplicity, a, z)


def crossing(i, cut=2, H=47, N=3):
    """Separate the prices of the two copies by correlated low digits."""
    r = Random(i + 8193)
    n = 3 * N
    p = [r.randrange(2) for _ in range(2 * n)]
    d = n - 2
    order = r.sample(range(2 * n), 2 * n)
    E = []
    for a in range(n):
        for b in range(n):
            if a == b:
                continue
            if a // N == b // N:
                x = 0
            elif a % N == b % N:
                x = 1
            else:
                continue
            small = x + p[a] + p[b + n]
            bit = int(small >= cut)
            cost = small + d * bit
            high = small + H + d * (1 - bit)
            E.extend([(order[a], order[b + n], cost), (order[a], order[b + n], high)])
    r.shuffle(E)
    target = 1 + (n // 2) * (d + H) + sum(p)
    return 2 * n, E, target, H


def translated(i):
    """Move the same target into two different candidate layers modulo 47."""
    n, E, t, mod = crossing(7)
    choices = [(x, y) for x, y, w in E if w == 9]
    a, b = choices[i % len(choices)]
    k = 2 if i < len(choices) else 4
    p = [-k if x in (a, b) else k for x in range(n)]
    return n, [(x, y, w + p[x] + p[y]) for x, y, w in E], t + sum(p), mod


def optional(i):
    """Offer a surcharge on all or a seeded subset of the moves."""
    n, E, t, H = crossing(7)
    fee = (103, 111)[i % 2]
    a = i // 2
    if a == 0:
        add = E
    else:
        r = Random(510 + i)
        add = [entry for entry in E if r.randrange(8) < (2, 5, 7)[(a - 1) % 3]]
    return n, E + [(u, v, k + fee) for u, v, k in add], t


def regular():
    """A sparse 14 by 14 weighted assignment with a missing middle total."""
    rng = Random(800567)
    choices = {}
    for _ in range(4):
        while True:
            p = rng.sample(range(14), 14)
            if all((u, v) not in choices for u, v in enumerate(p)):
                break
        for u, v in enumerate(p):
            choices[u, v] = rng.randrange(300)
    edges = [(u, v + 14, w) for (u, v), w in choices.items()]
    rng.shuffle(edges)
    return 28, edges, 1799


def expanded_rows(size=4):
    """Make the possible prices at each row mutually exclusive, without parallels."""
    if size not in (3, 4):
        raise ValueError(size)
    n, E, t, _ = crossing(7)
    # Reconstruct the two sides of the shuffled graph.
    side = {0: 0}
    adj = [[] for _ in range(n)]
    for a, b, c in E:
        adj[a].append(b)
        adj[b].append(a)
    todo = [0]
    for u in todo:
        for v in adj[u]:
            if v not in side:
                side[v] = 1 - side[u]
                todo.append(v)
            assert side[u] != side[v]
    row = {u: i for i, u in enumerate(sorted(u for u in side if not side[u]))}
    col = {u: i for i, u in enumerate(sorted(u for u in side if side[u]))}
    choices = {}
    for a, b, c in E:
        if a not in row:
            a, b = b, a
        choices.setdefault((row[a], col[b]), []).append(c)
    rng = Random(612165)
    width = 9 * size
    edges = [
        (u * size + j, width + 9 + u * (size - 1) + k, 0)
        for u in range(9)
        for k in range(size - 1)
        for j in range(size)
    ]
    compact = []
    for (u, v), prices in sorted(choices.items()):
        extras = [rng.choice(prices)] if size == 3 else prices
        for j, c in enumerate(prices + [a + 103 for a in extras]):
            edges.append((u * size + j, width + v, c))
            compact.append((u, 9 + v, c))
    rng.shuffle(edges)
    return 2 * width, edges, t, compact


def gated_grid():
    """Attach a chain of 20 triples to two copies of one grid cell."""
    from itertools import product

    cells = list(product(range(5), repeat=2)) + [(0, 0)]
    # One extra row and one extra column join the two copies of cell (0,0).
    first = 27
    size = 87
    exits = [0, 25, 26]
    layers = [list(range(i, i + 3)) for i in range(first, size, 3)] + [exits]
    dest = {xy: [j] for j, xy in enumerate(cells)}
    dest[0, 0] = exits + layers[0]
    edges = []
    for i, (x, y) in enumerate(cells):
        for a, b in ((1, 0), (-1, 0), (0, 1), (0, -1)):
            for j in dest[(x + a) % 5, (y + b) % 5]:
                edges.append((i, size + j, int(a != 0)))
    edges.extend((26, size + j, 0) for j in dest[0, 0])
    for k, rows in enumerate(layers[:-1]):
        for u in rows:
            for w in (0, 1):
                edges.extend((u, size + v, w) for v in layers[k + w])
    return dict(n=2 * size, edges=edges, r=43)


def separate_grid():
    """A five-by-five grid and a separate ring of 19 triples."""
    from itertools import product

    n = 82
    edges = []
    for x, y in product(range(5), repeat=2):
        for a, b in ((1, 0), (-1, 0), (0, 1), (0, -1)):
            edges.append((x * 5 + y, n + ((x + a) % 5) * 5 + (y + b) % 5, int(a != 0)))
    for i, j, col, c in product(range(19), range(3), range(3), range(2)):
        edges.append((25 + i * 3 + j, n + 25 + ((i + c) % 19) * 3 + col, c))
    return dict(n=2 * n, edges=edges, r=41)


def shared_columns(prices, free, seed=1):
    """Each noncentral item can keep its price or move to a common column."""
    if min(prices) <= 0 or free < 1:
        raise ValueError("prices and number of free columns must be positive")
    n = free + len(prices)
    empty = [(x, n + y, 0) for x in range(n) for y in range(n) if x < free or y < free]
    local = [(i, n + i, p) for i, p in enumerate(prices, start=free)]
    rng = Random(seed)
    rng.shuffle(local)
    rng.shuffle(empty)
    empty.sort(key=lambda e: e[1] >= n + free)
    return 2 * n, empty + local


def budget():
    n, E = shared_columns([5] * 10 + [17] * 7 + [18] * 7, 7)
    return n, E, 230


def corridor(k):
    """Two blue cliques, one blue bridge and two costly diagonal choices."""
    from itertools import combinations

    if k < 1:
        raise ValueError("positive k required")
    m = 4 * k
    E = [(u, v, 0) for b in (0, m) for u, v in combinations(range(b, b + m), 2)]
    E.append((0, m + 1, 0))
    E.extend((i, i + m, m + 1 if i < 2 else 1) for i in range(m))
    return binary((2 * m, E, m + 1 + 2 * k))


def bottleneck(k, s=None):
    """Two even cliques, s universal vertices, s further vertices and one long path."""
    from itertools import combinations

    m = 4 * k
    if s is None:
        s = m
    if k < 1 or s < 1:
        raise ValueError("k and s must be positive")
    Z = range(2 * m, 2 * m + s)
    D = range(2 * m + s, 2 * m + 2 * s)
    E = [
        (u, v, 0) for block in (range(m), range(m, 2 * m), Z) for u, v in combinations(block, 2)
    ]
    E.extend((z, v, 0) for z in Z for v in range(2 * m + 2 * s) if v not in Z)
    E.extend((u, v, 0) for u in D for v in (0, m))
    E.extend((i, i + m, 1 if i else m + 1) for i in range(m))
    return binary((2 * m + 2 * s, E, m + 1 + 2 * k))


def two_pools():
    """An assignment with two limited sets of reserve columns."""
    costs = [5] * 5 + [25] * 5 + [2] * 6 + [7] * 6
    n = 31
    edges = [(u, n + v, 0) for u in range(9) for v in range(n)]
    for i in range(9, n):
        reserve = range(4) if i < 19 else range(4, 9)
        edges.extend((i, n + j, 0) for j in reserve)
    diag = [(i, n + i, w) for i, w in enumerate(costs, start=9)]
    rng = Random(1)
    rng.shuffle(edges)
    edges.sort(key=lambda e: e[1] >= n + 9)
    rng.shuffle(diag)
    return binary((2 * n, edges + diag, 132))


def shutters(k):
    """The expensive pair blocks all escape edges from the selectors."""
    from itertools import combinations

    if k < 0:
        raise ValueError("nonnegative k required")
    m = 4 * k + 2
    n = m + 1
    A, B = range(n), range(n, 2 * n)
    E = [(a, b, 0) for G in (A, B) for a, b in combinations(G, 2)]
    E.extend((a, n + a, 0) for a in range(1, n))
    E.append((0, n, m + 1))
    for i in range(1, n):
        u = 2 * n + i - 1
        E.extend(((u, 0, 0), (u, n, 0), (u, i, 2), (u, n + i, 1)))
    return binary((2 * n + m, E, 2 * m + 1 + m // 2))


def binary(weighted):
    n, E, t = weighted[:3]
    size, arcs, shift = lift(n, E)
    return dict(n=size, r=t + shift, edges=arcs)


def generate(name):
    """All these inputs have independently known answers."""
    if name == "shutters":
        return shutters(10)
    if name == "two_pools":
        return two_pools()
    if name == "bottleneck":
        return bottleneck(10)
    if name == "budget":
        return binary(budget())
    if name == "periods":
        from joint_counts import three, rings

        box = three(1)
        return rings(box.periods, box.sizes, shuffle=7)
    if name == "gated":
        return gated_grid()
    if name == "separate":
        return separate_grid()
    if name == "regular":
        return binary(regular())
    if name == "rows":
        return binary(expanded_rows())
    if name == "rare":
        return rare()
    if name == "grid":
        return binary(grid())
    if name == "stacked":
        return binary(stacked(0))
    if name == "shifted":
        return binary(shifted(0))
    if name == "crossing":
        return binary(crossing(7))
    if name == "translated":
        return binary(translated(0))
    if name == "optional":
        return binary(optional(0))
    if name == "blocks":
        return binary((24, board_graph(triple_blocks()), 43))
    if name == "odd":
        return petstar(5)
    if name == "ring":
        n, E, t, _ = ring("order", 1923)
        return dict(n=n, edges=E, r=t)
    raise ValueError(name)


if __name__ == "__main__":
    import argparse
    import json

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "name",
        choices=[
            "rare",
            "regular",
            "periods",
            "budget",
            "two_pools",
            "shutters",
            "bottleneck",
            "gated",
            "separate",
            "rows",
            "grid",
            "stacked",
            "shifted",
            "crossing",
            "translated",
            "optional",
            "blocks",
            "odd",
            "ring",
        ],
    )
    print(json.dumps(generate(parser.parse_args().name), separators=(",", ":")))
