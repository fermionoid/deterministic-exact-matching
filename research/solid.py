"""Exact small-instance checks for the integral relation theorem in solid.md.

All graph routines take vertices 0,...,n-1. The relation checker regards
parallel copies as distinct. The simple-graph enumerator and the fractional
matching test only use adjacency masks. Standard library only.
"""
from functools import lru_cache
from itertools import combinations

from verify_lift import Echelon, adjacent, matchings


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def adjacency(n, edges):
    graph = [0] * n
    for i, j in edges:
        if not (0 <= i < n and 0 <= j < n and i != j):
            raise ValueError((i, j))
        graph[i] |= 1 << j
        graph[j] |= 1 << i
    return tuple(graph)


def edge_list(graph):
    return [(i, j) for i, row in enumerate(graph) for j in bits(row) if i < j]


def canonical(graph):
    """A canonical graph code, without relying on a table of graph IDs.

    Vertices agreeing on the previous columns are kept in ordered blocks.
    In the first block, choose a row maximizing the list of neighbor counts
    into these blocks. Split each block into neighbors then nonneighbors.
    Try all ties except pairs whose transposition preserves the entire graph.
    The counts and block sizes recover every row in the chosen order.
    """
    def visit(groups):
        if not groups:
            return ()
        candidates, best = [], None
        for i in bits(groups[0]):
            row = graph[i]
            key = tuple((row & g).bit_count() for g in groups)
            if best is None or key > best:
                best, candidates = key, [i]
            elif key == best and not any(
                (row ^ graph[j]) & ~((1 << i) | (1 << j)) == 0
                for j in candidates
            ):
                candidates.append(i)
        suffix = None
        for i in candidates:
            row = graph[i]
            blocks = tuple(z for g in groups
                           for z in (g & row, g & ~row & ~(1 << i)) if z)
            candidate = visit(blocks)
            if suffix is None or candidate > suffix:
                suffix = candidate
        return (best,) + suffix

    return visit(((1 << len(graph)) - 1,)) if graph else ()


def layers(n):
    """All unlabeled simple graphs up to n via adding a minimum-degree vertex."""
    layer = [()]
    yield layer
    for m in range(n):
        new = {}
        for g in layer:
            max_d = min((x.bit_count() + 1 for x in g), default=0)
            for d in range(max_d + 1):
                for neighborhood in combinations(range(m), d):
                    mask = sum(1 << i for i in neighborhood)
                    if any(x.bit_count() < d and not (mask >> i & 1)
                           for i, x in enumerate(g)):
                        continue
                    h = tuple(x | ((mask >> i & 1) << m)
                              for i, x in enumerate(g)) + (mask,)
                    new[canonical(h)] = h
        layer = list(new.values())
        yield layer


def fractional_obstruction(graph):
    """Return disjoint odd cycles and isolated pairs covering every vertex.

    On even order, a nonintegral extreme point of the nonnegative degree
    equations has exactly this form, with at least two odd cycles.
    """
    @lru_cache(None)
    def tiles(vertices):
        root = (vertices & -vertices).bit_length() - 1
        seen, options = set(), {}
        for j in bits(vertices & graph[root]):
            options[(1 << root) | (1 << j)] = (root, j)

        def walk(used, path):
            last = path[-1]
            key = used, last
            if key in seen:
                return
            seen.add(key)
            if len(path) >= 3 and len(path) % 2 and graph[last] >> root & 1:
                options[used] = path
            for j in bits(graph[last] & vertices & ~used):
                walk(used | (1 << j), path + (j,))

        walk(1 << root, (root,))
        return tuple(options.items())

    @lru_cache(None)
    def visit(vertices, has_odd):
        if not vertices:
            return () if has_odd else None
        for mask, tile in tiles(vertices):
            rest = visit(vertices ^ mask, has_odd or len(tile) > 2)
            if rest is not None:
                return (tile,) + rest
        return None

    return visit((1 << len(graph)) - 1, False)


def integer_basis(rows):
    """Eliminate by unimodular row operations and retain the nonzero rows."""
    pivots = {}
    for v in rows:
        row = list(v)
        for i in range(len(row)):
            if not row[i]:
                continue
            if i in pivots:
                other = pivots[i]
                while row[i]:
                    q = other[i] // row[i]
                    other, row = row, [a - q*b for a, b in zip(other, row)]
                pivots[i] = other if other[i] > 0 else [-x for x in other]
            else:
                pivots[i] = row if row[i] > 0 else [-x for x in row]
                break
    return list(pivots.values())


def diagonal(rows):
    """Diagonalize by row and column operations. Divisibility order is unused."""
    matrix = integer_basis(rows)
    answer = []
    while matrix:
        # Alternate Euclidean row and column reduction until a pivot
        # is alone in its row and column. No division by a nonunit.
        i, j = min(((i, j) for i, row in enumerate(matrix)
                    for j, v in enumerate(row) if v),
                   key=lambda pos: abs(matrix[pos[0]][pos[1]]))
        matrix[0], matrix[i] = matrix[i], matrix[0]
        for row in matrix:
            row[0], row[j] = row[j], row[0]
        a = matrix[0][0]
        for i, row in enumerate(matrix[1:], 1):
            if row[0]:
                q = row[0] // a
                matrix[i] = [b - q*c for b, c in zip(row, matrix[0])]
        for j, v in enumerate(matrix[0][1:], 1):
            if v:
                q = v // a
                for row in matrix:
                    row[j] -= q * row[0]
        if any(matrix[0][1:]) or any(row[0] for row in matrix[1:]):
            continue
        answer.append(abs(a))
        matrix = [row[1:] for row in matrix[1:]]
    return answer


def relations(pm, edges, triples=True):
    """Generate context differences, then six-term clique relations."""
    total = len(pm)
    linked = [0] * total
    pairs = {}
    for i, j in combinations(range(total), 2):
        if not adjacent(pm[i], pm[j], edges):
            continue
        linked[i] |= 1 << j
        linked[j] |= 1 << i
        a, b = pm[i] & ~pm[j], pm[j] & ~pm[i]
        if b < a:
            a, b, i, j = b, a, j, i
        if (a, b) in pairs:
            p, q = pairs[a, b]
            row = [0] * total
            row[i] += 1
            row[j] -= 1
            row[p] -= 1
            row[q] += 1
            yield row
        else:
            pairs[a, b] = i, j
    if not triples:
        return
    # In base four, a sum of three incidence vectors has no carries.
    code = [sum(1 << (2*j) for j in bits(m)) for m in pm]
    buckets = {}
    for i in range(total):
        for j in bits(linked[i] & ~((1 << (i+1)) - 1)):
            common = linked[i] & linked[j]
            for k in bits(common & ~((1 << (j+1)) - 1)):
                key = code[i] + code[j] + code[k]
                clique = common & linked[k]
                for a, b, c in buckets.get(key, ()):
                    if all(clique >> u & 1 for u in (a, b, c)):
                        row = [0] * total
                        for u in (i, j, k):
                            row[u] = 1
                        for u in (a, b, c):
                            row[u] = -1
                        yield row
                buckets.setdefault(key, []).append((i, j, k))


def certificate(n, edges, triples=True):
    """Return PM count, upper bound on nullity, and relation diagonal.

    If nullity <= len(diag) and all entries equal 1, the generated lattice
    is the entire integer kernel. A larger upper bound is inconclusive.
    """
    pm = list(matchings(n, edges))
    rank = Echelon()
    for mask in pm:
        rank.insert([1] + [(mask >> j) & 1 for j in range(len(edges))])

    def checked():
        for row in relations(pm, edges, triples):
            active = [(pm[i], v) for i, v in enumerate(row) if v]
            assert sum(row) == 0
            assert all(sum(v for m, v in active if m >> j & 1) == 0
                       for j in range(len(edges)))
            yield row

    return len(pm), len(pm) - len(rank), diagonal(checked())
