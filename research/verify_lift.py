"""Exact finite checks of the short-relation lemma in finite-types.md.

For each support, index the perfect matchings by i, with incidence rows m_i.
An exchange d=m_j-m_i on one cycle has lifted value f_j-f_i. Two sums of at
most two exchanges with the same edge vector give a linear constraint on f,
valid for every weight assignment and every map preserving relations of
length at most four. Thus the constraints annihilate every column of m.

The two ranks modulo a prime are lower bounds on the rational ranks. If they
sum to the number of matchings, the rational dimensions must be exact.
Testing nonbipartite examples is exploratory. No external packages needed.
"""

from itertools import combinations, product

PRIME = 1000000007


class Echelon:
    def __init__(self):
        self.pivots = {}

    def __len__(self):
        return len(self.pivots)

    def insert(self, v):
        v = list(v)
        for j in range(len(v)):
            if v[j] % PRIME == 0:
                continue
            if j not in self.pivots:
                inv = pow(v[j], -1, PRIME)
                self.pivots[j] = [(u * inv) % PRIME for u in v[j:]]
                return
            x = v[j] % PRIME
            for i, a in enumerate(self.pivots[j], j):
                v[i] = (v[i] - x * a) % PRIME


def matchings(n, edges):
    """Yield a bit mask of edge indices for each perfect matching."""
    incident = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        incident[u].append((v, i))
        incident[v].append((u, i))

    def visit(free, selected):
        if not free:
            yield selected
            return
        u = min(free)
        for v, i in incident[u]:
            if v in free:
                yield from visit(free - {u, v}, selected | (1 << i))

    yield from visit(set(range(n)), 0)


def adjacent(x, y, edges):
    rest = [e for i, e in enumerate(edges) if (x ^ y) & (1 << i)]
    if not rest:
        return False
    reached = set(rest.pop())
    while rest:
        for i, edge in enumerate(rest):
            if not reached.isdisjoint(edge):
                reached.update(rest.pop(i))
                break
        else:
            return False
    return True


def rank_deficit(masks, edges):
    """Return zero for a rank certificate. A positive result needs more study."""
    n = len(masks)
    rows = [[1] + [(m >> j) & 1 for j in range(len(edges))] for m in masks]
    space = Echelon()
    for row in rows:
        space.insert(row)
    need = n - len(space)
    if not need:
        return 0

    constraints = Echelon()
    # Signed base 5 encodings are injective on {-2,-1,0,1,2}^E.
    encode = [sum(d * 5**j for j, d in enumerate(row)) for row in rows]
    moves = [(0, ())]
    for i, j in combinations(range(n), 2):
        if adjacent(masks[i], masks[j], edges):
            delta = encode[j] - encode[i]
            moves.append((delta, ((i, -1), (j, 1))))
            moves.append((-delta, ((j, -1), (i, 1))))
    first = {}
    for i, (a, x) in enumerate(moves):
        for j in range(i + 1):
            b, y = moves[j]
            delta = a + b
            if delta not in first:
                first[delta] = x + y
                continue
            row = [0] * n
            for u, value in x + y:
                row[u] += value
            for u, value in first[delta]:
                row[u] -= value
            if any(row):
                constraints.insert(row)
                if len(constraints) == need:
                    return 0
    return need - len(constraints)


def check_all_subgraphs(n, edges):
    base = list(matchings(n, edges))
    # Dynamic programming over deleted edges. Identical sets of remaining
    # perfect matchings have identical incidence rows and exchange relations.
    remaining = {tuple(base): 1}
    for j in range(len(edges)):
        updated = dict(remaining)
        for choices, freq in remaining.items():
            sub = tuple(m for m in choices if not (m >> j) & 1)
            updated[sub] = updated.get(sub, 0) + freq
        remaining = updated
    assert sum(remaining.values()) == 2 ** len(edges)
    for support in remaining:
        gap = rank_deficit(support, edges)
        if gap:
            raise AssertionError((n, edges, support, gap))
    return sum(remaining.values()), len(remaining)


if __name__ == "__main__":
    for name, n, edges in (
        ("K4,4", 8, list(product(range(4), range(4, 8)))),
        ("K6", 6, list(combinations(range(6), 2))),
    ):
        number, distinct = check_all_subgraphs(n, edges)
        print(name, "subgraphs:", number, "distinct PM families:", distinct, "all certified")

def check_triangle_expansion():
    """A Petersen graph with one vertex replaced by a triangle."""
    edges = ([(1, 2), (2, 3), (3, 4), (0, 1), (4, 10), (11, 5),
              (0, 10), (0, 11), (10, 11)]
             + [(i, i + 5) for i in range(1, 5)]
             + [(i + 5, (i + 2) % 5 + 5) for i in range(5)])
    pm = list(matchings(12, edges))
    red = sum(1 << j for j in (1, 3, 4, 5, 14, 15))
    weights = [(x & red).bit_count() for x in pm]
    assert weights == [6, 3, 1, 3, 3, 1, 1, 3]
    assert all(adjacent(x, y, edges) for x, y in combinations(pm, 2))
    relation = [-2, 1, -1, 2, 1, -1, -1, 1]
    assert sum(relation) == 0
    for j in range(len(edges)):
        assert sum(c * ((x >> j) & 1) for c, x in zip(relation, pm)) == 0
    phi = {0: 0, 2: 0, 3: 1, 5: 1, -2: 0, -3: -1, -5: -1}
    for pattern in product(phi, repeat=4):
        if not sum(pattern):
            assert not sum(map(phi.get, pattern))
    lifted = [int(x == red) for x in pm]
    for i, j in product(range(8), repeat=2):
        assert lifted[j] - lifted[i] == phi[weights[j] - weights[i]]
    assert sum(c * v for c, v in zip(relation, lifted)) == -2
    print("Petersen triangle expansion: four-term lift fails, weights", weights)


if __name__ == "__main__":
    check_triangle_expansion()
