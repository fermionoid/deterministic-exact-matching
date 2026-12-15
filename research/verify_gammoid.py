"""Reproducible finite checks for gammoid.py and tight_matching.py.

The reference linkage test enumerates all vertex cuts, and the reference
matching test recursively pairs vertices. The projection checks evaluate
differential identities at finite-field points, not symbolic equivalences.
"""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from random import Random

from gammoid import Gammoid, _limit
from tight_matching import BASE, RED, BLUE, tight_spectrum, special_spectrum


def subsets(items, k=None):
    items = tuple(sorted(items))
    sizes = range(len(items)+1) if k is None else (k,)
    for i in sizes:
        for row in combinations(items, i):
            yield frozenset(row)


class Reference:
    """Enumerate all sets and their boundaries, independently of max flow."""
    def __init__(self, n, arcs, sources):
        self.n = n
        self.sources = set(sources)
        self.pred = [set() for _ in range(n)]
        for u, v in arcs:
            self.pred[v].add(u)
        sets = tuple(subsets(range(n)))
        self.borders = {s: frozenset(v for v in s if v in self.sources or
                                     self.pred[v]-s) for s in sets}
        self.rank, self.closure = {}, {}
        for s in reversed(sets):
            value, closed = len(self.borders[s]), s
            for x in range(n):
                if x in s:
                    continue
                plus = s | {x}
                if self.rank[plus] < value:
                    value, closed = self.rank[plus], self.closure[plus]
                elif self.rank[plus] == value:
                    closed = closed | self.closure[plus]
            self.rank[s], self.closure[s] = value, closed
            assert len(self.borders[closed]) == value

    def success(self, row, y):
        return self.rank[y.union(row)] == len(y)+len(row)

    def forbidden(self, x, y, r, stats):
        """Construct the witness-dependent obstruction list from the proof."""
        labels = set()
        def visit(index, query):
            labels_here = tuple(x[i] for i in index)
            assert self.success(labels_here, query)
            h = self.closure[query]
            boundary = self.borders[h]
            for d in subsets(boundary):
                if d:
                    labels.add((index, d))
            if len(index) <= 1:
                return
            for u in sorted(boundary-self.sources):
                v = min(self.pred[u]-h)
                for i in index:
                    loc = tuple(j for j in index if j != i)
                    if self.success(tuple(x[j] for j in loc), query | {v}):
                        stats["child_queries"] += 1
                        visit(loc, query | {v})
                        break
                else:
                    raise AssertionError("no valid coordinate omission")
        visit(tuple(range(len(x))), y)
        assert len(labels) <= _limit(r, len(x), False)
        return labels


def audit(n, arcs, sources, r, rng, exhaustive):
    ref = Reference(n, arcs, sources)
    net = Gammoid(n, arcs, sources)
    stats = Counter(graphs=1)
    queries = list(ref.rank)
    if not exhaustive:
        queries = rng.sample(queries, min(12, len(queries)))
    for t in queries:
        assert net.closure(t) == ref.closure[t]
        assert set(net.boundary(t)) == ref.borders[ref.closure[t]]
        stats["closures"] += 1
    if exhaustive:
        # All ordered candidate tuples. Reversed pairs have the same flat
        # but different position labels. All successes serve as witnesses.
        sizes = range(1, r+1)
    else:
        sizes = [rng.randint(1, min(4, r))]
    for k in sizes:
        rows = [tuple(x) for x in permutations(range(n), k)
                if ref.success(x, frozenset())]
        if not exhaustive and len(rows) > 44:
            rows = rng.sample(rows, 44)
        if not rows:
            continue
        costs = [rng.randrange(-8, 9) for _ in rows]
        priorities = [(costs[i], i) for i in range(len(rows))]
        chosen = net.representatives(rows, r, costs=costs)
        sig = [set(net.signature(row, r)) for row in rows]
        stats["rows"] += len(rows)
        stats["retained"] += len(chosen)
        possible = [y for y in ref.rank if len(y) <= r-k and ref.rank[y] == len(y)]
        if not exhaustive and len(possible) > 8:
            possible = rng.sample(possible, 8)
        for y in possible:
            good = [ref.success(row, y) for row in rows]
            stats["extension_queries"] += 1
            best = min((priorities[i] for i, p in enumerate(good) if p), default=None)
            after = min((priorities[i] for i in chosen if good[i]), default=None)
            assert best == after, (n, arcs, sources, r, k, rows, y, costs, chosen)
            for witness in [i for i, val in enumerate(good) if val][:None if exhaustive else 3]:
                obstacles = ref.forbidden(rows[witness], y, r, stats)
                assert sig[witness].isdisjoint(obstacles)
                for i, allowed in enumerate(good):
                    if not allowed:
                        assert sig[i] & obstacles, (arcs, sources, r, y, rows[witness], rows[i])
                        stats["blocked"] += 1
                stats["witness_queries"] += 1
    for key in ('growth_steps', 'menu_nodes', 'search_nodes', 'max_depth'):
        stats[key] = net.stats[key]
    return stats


def all_small(i):
    # 4 vertices, all 12 possible nonloop arcs and all 15 nonempty source sets.
    arcs = [(u, v) for j, (u, v) in enumerate(permutations(range(4), 2))
            if i // 15 >> j & 1]
    sources = [v for v in range(4) if (i % 15 + 1) >> v & 1]
    return audit(4, arcs, sources, len(sources), Random(5551+i), True)


def larger(i):
    rng = Random(401982+i)
    n = rng.randint(5, 9)
    prob = rng.choice([0.12, 0.19, 0.28, 0.45, 0.65])
    arcs = [(a, b) for a, b in product(range(n), repeat=2) if rng.random() < prob]
    sources = rng.sample(range(n), rng.randint(2, n))
    r = rng.randint(2, min(len(sources), 6))
    result = audit(n, arcs, sources, r, rng, False)
    result["truncated"] = int(r < len(sources))
    return result


def enumerate_matchings(n, rows):
    """Reference table of (number special, number red) over all perfect matchings."""
    incident = [[] for _ in range(n)]
    for u, v, c in rows:
        incident[u].append((v, c))
        incident[v].append((u, c))

    @lru_cache(None)
    def count(mask):
        if not mask:
            return {(0, 0)}
        v = mask.bit_length()-1
        rest = mask ^ (1 << v)
        return {(i+(tag != BASE), j+(tag == RED)) for u, tag in incident[v]
                if rest >> u & 1 for i, j in count(rest ^ (1 << u))}
    @lru_cache(None)
    def base_size(mask):
        if not mask:
            return 0
        v = mask.bit_length()-1
        rest = mask ^ (1 << v)
        return max([base_size(rest)] +
                   [1+base_size(rest ^ (1 << u)) for u, tag in incident[v]
                    if tag == BASE and rest >> u & 1])
    full = (1 << n)-1
    return count(full), base_size(full)


def check_graph(n, rows, extra):
    pairs, size = enumerate_matchings(n, rows)
    data = tight_spectrum(n, rows)
    expected = n//2-size if not n % 2 else None
    assert data.required_special == expected
    assert data.maximum_special == max((x for x, _ in pairs), default=None)
    assert data.complete == all(x == expected for x, _ in pairs)
    stats = Counter(graphs=1, complete=int(data.complete),
                    restricted=int(not data.complete), partial_gap=int(
                        {k for _, k in pairs} != {k for x, k in pairs if x == expected}))

    def verify(table, target):
        stats["queries"] += 1
        assert set(table) == {k for x, k in pairs if x == target}, (n, rows, target, pairs, table)
        for k, chosen in table.items():
            assert len(set(chosen)) == len(chosen) == n//2
            assert all(0 <= e < len(rows) for e in chosen)
            assert sorted(v for e in chosen for v in rows[e][:2]) == list(range(n))
            assert sum(rows[e][2] != BASE for e in chosen) == target
            assert sum(rows[e][2] == RED for e in chosen) == k
            stats["witnesses"] += 1

    verify(data.witnesses, expected)
    for h in extra:
        if expected is not None and expected+h <= n//2:
            verify(special_spectrum(n, rows, expected+h), expected+h)
            stats["extra_queries"] += 1
    for key in ('same_flat', 'dependent', 'search_nodes', 'input_tuples',
                'output_tuples', 'max_depth'):
        stats[key] = data.statistics.get(key, 0)
    return stats


def boards(i):
    rows = [(u, v, x-1) for j, (u, v) in enumerate(combinations(range(4), 2))
            if (x := ((i >> (2*j)) & 3))]
    return check_graph(4, rows, [1, 2])


def planted(i):
    rng = Random(2026121120+i)
    n = 2*rng.randint(2, 6)
    if i % 47 == 1:
        n -= 1
    rows = []
    p, p1 = rng.choice([0.05, 0.12, 0.25, 0.5]), rng.choice([0.07, 0.2, 0.42])
    for u, v in combinations(range(n), 2):
        for tag in (BASE, RED, BLUE):
            if rng.random() < (p if tag == BASE else p1):
                rows.append((u, v, tag))
                if rng.random() < 0.15:
                    rows.append((v, u, tag))
    # A small injected matching sometimes crosses all three edge types.
    if i % 2 == 1:
        order = rng.sample(range(n), n)
        rows += [(u, v, rng.randrange(3)) for u, v in zip(order[::2], order[1::2])]
    rng.shuffle(rows)
    return check_graph(n, rows, [1, 2] if n <= 6 else [1] if n <= 8 else [])


def structured(i):
    # Uniform rank four. Each special edge has its own pair of endpoints.
    rng = Random(804000+i)
    q = 2
    count = 22+i % 17
    num = 2*count
    other = num-2*q
    special = [(2*j, 2*j+1, RED) for j in range(count)]
    # Also include a disjoint list in the other color, in a different order.
    perm = rng.sample(range(num), num)
    for j in range(count):
        special.append((perm[2*j], perm[2*j+1], BLUE))
    base = [(a, num+b, BASE) for a in range(num) for b in range(other)]
    rows = base + special
    data = tight_spectrum(num+other, rows)
    assert data.complete and data.required_special == 2
    assert set(data.witnesses) == {0, 1, 2}
    assert data.statistics["search_nodes"] > 0
    assert data.statistics["output_tuples"] < data.statistics["input_tuples"]
    for k, sol in data.witnesses.items():
        assert sorted(z for j in sol for z in rows[j][:2]) == list(range(num+other))
        assert sum(rows[j][2] == RED for j in sol) == k
    stats = Counter(graphs=1, witnesses=3)
    for key in ("input_tuples", "output_tuples", "search_nodes", "max_depth"):
        stats[key] = data.statistics[key]
    return stats


def inverse(mat, prime):
    """Inverse by elementary row operations or None if singular."""
    n = len(mat)
    rows = [list(row)+[int(i == j) for j in range(n)] for i, row in enumerate(mat)]
    for i in range(n):
        j = next((j for j in range(i, n) if rows[j][i] % prime), None)
        if j is None:
            return None
        rows[i], rows[j] = rows[j], rows[i]
        b = pow(rows[i][i], -1, prime)
        rows[i] = [(x*b) % prime for x in rows[i]]
        for k in range(n):
            if k == i:
                continue
            b = rows[k][i]
            rows[k] = [(x-b*y) % prime for x, y in zip(rows[k], rows[i])]
    return [row[n:] for row in rows]


def projection(i):
    """Stress the differential identities with a deliberately moving query.

    Independent entries of the resolvent are evaluated modulo a prime.
    Take a two-dimensional projection killing a chosen linear combination
    of the two endpoints. This test does not invoke an identity test.
    """
    p = 1000003
    rng = Random(159771+i)
    n = 6+i % 7
    # Rejection sampling only to avoid a pole at a numerical evaluation.
    for _ in range(30):
        a = [[rng.randrange(1, p) if rng.random() < .64 or u == v else 0
              for v in range(n)] for u in range(n)]
        k = inverse([[(int(u == v)-a[u][v]) % p for v in range(n)]
                     for u in range(n)], p)
        if k is None:
            continue
        t1, t2 = rng.sample(range(3, n), 2)
        h = rng.randrange(1, p)
        b = [(line[t1]+h*line[t2]) % p for line in k]
        if b[0] == 0:
            continue
        # Rank-two map on three source rows, killing z = b[:3].
        q, w = (b[1]*pow(b[0], -1, p)) % p, (b[2]*pow(b[0], -1, p)) % p
        first = [(k[1][v]-q*k[0][v]) % p for v in range(n)]
        second = [(k[2][v]-w*k[0][v]) % p for v in range(n)]
        if first[t1] or second[t1]:
            break
    else:
        raise ArithmeticError("unable to get a regular evaluation")
    left = (second[t1], -first[t1])
    alpha = [(left[0]*x+left[1]*y) % p for x, y in zip(first, second)]
    assert alpha[t1] == alpha[t2] == 0
    assert any(alpha)
    g = {}
    for v, u in product(range(n), repeat=2):
        if not a[v][u]:
            continue
        # Differentiate both coordinates of the projection by quotient rule.
        dz = [k[s][v]*b[u] % p for s in range(3)]
        dq, dw = ((dz[j]*b[0]-b[j]*dz[0])*pow(b[0], -2, p) % p for j in (1, 2))
        g[v, u] = (left[0]*dq+left[1]*dw)*b[0] % p
        assert g[v, u] == alpha[v]*b[u] % p
    stats = Counter(graphs=1, products=len(g))
    for v in range(n):
        assert (g[v, v]-sum(a[v][u]*g[v, u] for u in range(n) if a[v][u])) % p == 0
        stats["balances"] += 1
        for u in range(n):
            if not a[v][u]:
                continue
            for z in range(n):
                if a[z][u]:
                    assert (alpha[z]*g[v, u]-alpha[v]*g[z, u]) % p == 0
                    stats["cross_products"] += 1
    return stats


CHECKS = {"small": (all_small, 15*4096), "larger": (larger, 2000),
          "boards": (boards, 4096), "planted": (planted, 2400),
          "projection": (projection, 1000), "structured": (structured, 6)}


def run(family, start, stop):
    check, limit = CHECKS[family]
    if not 0 <= start <= stop <= limit:
        raise ValueError("invalid half-open range")
    counts = Counter()
    for i in range(start, stop):
        values = check(i)
        for key, value in values.items():
            if key.startswith("max_"):
                counts[key] = max(counts[key], value)
            else:
                counts[key] += value
    return counts


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--family", choices=tuple(CHECKS))
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--stop", type=int)
    args = parser.parse_args()
    if args.family:
        limit = CHECKS[args.family][1] if args.stop is None else args.stop
        print(args.family, dict(run(args.family, args.start, limit)))
    else:
        if args.start or args.stop is not None:
            parser.error("specify a family with --start or --stop")
        for name, size in [("small", 20), ("larger", 8), ("projection", 12),
                           ("boards", 16), ("planted", 10), ("structured", 1)]:
            print(name, dict(run(name, 0, size)))
