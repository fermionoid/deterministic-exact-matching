"""Independent finite checks for walks.md. Python 3.10+ and NetworkX."""
from collections import Counter
from itertools import product, combinations
from random import Random

from ascent import budget, screen
from group_walk import solve
from fixed_group import Group
from layered import contract
from verify_layered import attainable
from verify_transfer import P, ROOT, rank_det, transfer


def no_walk(n, s, t, E, cut, start, join, accept):
    seen = {(i, start) for i in range(n, n+s) if i not in cut}
    todo = list(seen)
    for u, x in todo:
        if u >= n+s and accept(x):
            return False
        for a, v, y in E:
            if a == u and v not in cut:
                h = join(x, y)
                if h is not None and (v, h) not in seen:
                    seen.add((v, h))
                    todo.append((v, h))
    return True


def check_ascent(n, s, t, E, d):
    ans = screen(n, s, t, E, d)
    _, steps = contract(n, s, t, E)
    arcs = [e[:3] for e in steps]
    if ans.witness is not None:
        chosen = [E[i] for i in ans.witness]
        for side in (0, 1):
            v = [e[side] for e in chosen]
            assert len(v) == len(set(v)) == n+1 and set(range(n)) <= set(v)
        assert sum(e[2] for e in chosen) == d
    else:
        assert len(ans.separator) <= budget(d)
        assert no_walk(n, s, t, arcs, ans.separator, 0,
                       lambda a, b: a+b if a+b <= d else None, lambda v: v == d)
    assert len({a for a, p, k in ans.rounds}) == len(ans.rounds)
    assert all(0 < k <= p*(a+1)**2 and p <= d-a for a, p, k in ans.rounds)
    return ans


def check_numeric(seed=231):
    rng, stat = Random(seed), Counter()
    for _ in range(500):
        n, s, t = rng.randint(1, 5), rng.randint(1, 3), rng.randint(1, 3)
        E = [(i, j, 0) for i, j in enumerate(rng.sample(range(n), n))]
        E += [(a, b, rng.choice([0, 1, 1, 2, 3, 4]))
              for a, b in product(range(n+s), range(n+t)) if rng.random() < .28]
        rng.shuffle(E)
        possible = attainable(n, s, t, E)
        for d in range(8):
            ans = check_ascent(n, s, t, E, d)
            if ans.status == "yes":
                assert d in possible
            stat[ans.status, d in possible] += 1
            stat["deletion rounds"] += len(ans.rounds)
    print("Integer costs", dict(stat))


def brute(n, k, edges, G):
    # Traverse a path, then pack cycles on the remaining vertices. A
    # distinguished empty action at an internal vertex leaves it unused.
    neighbors = [[] for _ in range(n+k)]
    for u, v, a in edges:
        neighbors[u].append((v, a))

    def cycles(free):
        if not free:
            return {G.zero}
        x = min(free)
        values = cycles(free-{x})

        def go(v, active, h):
            for y, a in neighbors[v]:
                z = G.add(h, a)
                if y == x:
                    values.update(G.add(z, t) for t in cycles(active))
                elif y in active:
                    go(y, active-{y}, z)
        go(x, free-{x}, G.zero)
        return values

    answers = set()

    def visit(u, free, h):
        for v, a in neighbors[u]:
            b = G.add(h, a)
            if v >= n+k:
                answers.update(G.add(b, y) for y in cycles(free))
            elif v in free:
                visit(v, free-{v}, b)

    vertices = set(range(n))
    for src in range(n, n+k):
        visit(src, vertices, G.zero)
    return cycles(vertices), answers


def evaluation(n, k, edges, G, rng):
    """Fourier transform over F_241. Return all coefficient matrices."""
    labels = sorted(G.full)
    m = len(labels)
    inv = pow(m, -1, P)
    for _ in range(25):
        chosen = [(u, v-k if v >= n else v, g, rng.randrange(1, P)) for u, v, g in edges]
        # The transfer routine separates sink offsets from source offsets.
        pieces = []
        for c in labels:
            chi = {a: pow(ROOT, sum(x*y*((P-1)//b)
                                   for x, y, b in zip(c, a, G.orders)), P) for a in labels}
            calculated = transfer(n, k, chosen, chi)
            if calculated is None:
                break
            pieces.append((chi, calculated[1]))
        else:
            return {a: [[inv*sum(pow(chi[a], -1, P)*data[i][j]
                                  for chi, data in pieces) % P for j in range(k)]
                        for i in range(k)] for a in labels}
    raise AssertionError("could not find a regular evaluation")


def verify_instance(n, k, E, orders, rng, check_solver=True, dag=False):
    G, stat = Group(orders), Counter()
    q = len(G.full)
    A, actual = brute(n, k, E, G)
    data = [evaluation(n, k, E, G, rng) for _ in range(3)]
    for t in G.full:
        if check_solver:
            obj = solve(n, k, k, E, orders, t)
            assert (obj.path is not None) == (t in actual)
            if obj.path is not None:
                seen = set()
                for i, chain in enumerate((obj.path, *obj.cycles)):
                    vertices = [E[j][0] for j in chain]+[E[chain[-1]][1]]
                    assert all(E[j][1] == vertices[a+1] for a, j in enumerate(chain))
                    if i:
                        assert vertices[0] == vertices[-1]
                        vertices.pop()
                    else:
                        assert n <= vertices[0] < n+k <= vertices[-1]
                    assert set(vertices).isdisjoint(seen) and len(vertices) == len(set(vertices))
                    seen.update(vertices)
            else:
                assert no_walk(n, k, k, E, obj.separator, G.zero, G.add, lambda x: x == t)
            stat["solved"] += 1
        if t not in actual:
            indices = [G.sub(t, h) for h in A]
            for p in data:
                matrix = [sum((p[a][i] for a in indices), []) for i in range(k)]
                assert rank_det(matrix)[0] <= q*(len(A)-1)
                assert rank_det([r for a in indices for r in p[a]])[0] <= q*(len(A)-1)
            stat["missing"] += 1
        if dag or A == {G.zero}:
            # A high numerical rank proves a symbolic lower bound. Failure
            # to find one in a few evaluations would only be inconclusive.
            r = max(rank_det(p[t])[0] for p in data)
            cap = min(k, r if dag else q*r)
            ok = any(no_walk(n, k, k, E, set(cut), G.zero, G.add, lambda x: x == t)
                     for w in range(cap+1) for cut in combinations(range(n+2*k), w))
            stat["cut_verified" if ok else "rank_inconclusive"] += 1
    return stat


def check_groups(seed=651):
    rng, total = Random(seed), Counter()
    for orders in ((2,), (3,), (2, 2), (5,)):
        vals = sorted(Group(orders).full)
        for mode in range(3):
            for case in range(24):
                n, k = rng.randrange(1, 6), rng.randrange(1, 5)
                edges = []
                for u, v in product(range(n+k), [*range(n), *range(n+k, n+2*k)]):
                    if mode == 0 and u < n and v <= u:
                        continue
                    if rng.random() < (.32 if u < n or v < n else .07):
                        h = vals[0] if mode == 1 and u < n and v < n else rng.choice(vals)
                        edges.append((u, v, h))
                total.update(verify_instance(n, k, edges, orders, rng, dag=(mode == 0)))
    print("Groups", dict(total))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    check_numeric()
    check_groups()
