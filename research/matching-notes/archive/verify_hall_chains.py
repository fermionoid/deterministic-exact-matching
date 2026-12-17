"""Independent small-graph checks of hall_chains.spectrum (Python >= 3.9)."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from random import Random
from time import perf_counter


def exhaustive(n, edges):
    """Count all perfect matchings by weight, using original edge multiplicities."""
    adj = [[] for _ in range(n)]
    for u, v, w in edges:
        if u != v:
            adj[u].append((v, w))
            adj[v].append((u, w))

    @lru_cache(None)
    def visit(mask):
        if not mask:
            return Counter({0: 1})
        u = (mask & -mask).bit_length() - 1
        rest = mask ^ (1 << u)
        counts = Counter()
        for v, w in adj[u]:
            if (rest >> v) & 1:
                for cost, multiplicity in visit(rest ^ (1 << v)).items():
                    counts[cost + w] += multiplicity
        return counts

    return visit((1 << n) - 1)


def check(n, edges, tree=None, force_gram=False):
    from hall_chains import spectrum

    edges = tuple(edges)
    truth = exhaustive(n, edges)
    actual = spectrum(n, edges, tree, brute=0) if force_gram else spectrum(n, edges, tree)
    case = n, edges, tree, force_gram
    assert isinstance(actual, dict), (case, actual)
    assert set(actual) == set(truth), (case, truth, actual)
    for cost, ids in actual.items():
        assert isinstance(cost, int) and isinstance(ids, tuple), (case, cost, ids)
        assert all(isinstance(e, int) and 0 <= e < len(edges) for e in ids), (case, ids)
        assert sorted(x for e in ids for x in edges[e][:2]) == list(range(n)), (case, ids)
        assert sum(edges[e][2] for e in ids) == cost, (case, cost, ids)
    return sum(truth.values())


def all_tiny():
    # Every unordered pair is absent, blue, red, or carries both colors.
    for n in range(5):
        pairs = list(combinations(range(n), 2))
        for masks in product(range(4), repeat=len(pairs)):
            edges = [(u, v, w) for (u, v), mask in zip(pairs, masks)
                     for w in (0, 1) if (mask >> w) & 1]
            yield n, edges, None


def tree_of(seq, rng):
    if len(seq) == 1:
        return seq[0]
    i = rng.randrange(1, len(seq))
    return tree_of(seq[:i], rng), tree_of(seq[i:], rng)


def random_cases():
    rng = Random(7287321)
    for n in (6, 8, 10, 12):
        for j in range(12):
            order = list(range(n))
            rng.shuffle(order)
            tree = tree_of(order, rng) if j % 3 else None
            if j in (4, 8):
                tree = order[0]
                for v in order[1:]:
                    tree = (tree, v)
            edges = []
            mode = j % 6
            color = rng.randrange(2)
            if n >= 10 and mode not in (0, 2) and not (n == 10 and j in (1, 3)):
                # Keep arbitrary nonuniform instances above, and use random
                # rectangles for wider cuts to limit the Hall chain count.
                groups = [tuple(order[i:i + 2]) for i in range(0, n, 2)]
                tree = tree_of(groups, rng)
                for i, group in enumerate(groups):
                    edges.append((*group, rng.randrange(2)))
                    for other in groups[:i]:
                        if rng.randrange(3):
                            w = rng.randrange(2)
                            for u, v in product(group, other):
                                edges.append((u, v, w))
                                if mode == 4:
                                    edges.extend([(v, u, 1 - w), (v, u, w)])
                rng.shuffle(edges)
                yield n, edges, tree
                continue
            for u, v in combinations(range(n), 2):
                if mode == 3 and (u < n // 2) == (v < n // 2):
                    continue
                if rng.random() > (0.18, 0.4, 0.96, 0.63, 0.25, 0.55)[mode]:
                    continue
                w = color if mode == 2 else rng.randrange(2)
                edges.append((u, v, w))
                if mode == 4 or (mode == 1 and rng.random() < 0.15):
                    edges += [(v, u, w), (v, u, 1 - w)]
            if j % 2:
                edges.extend((order[i], order[i + 1], rng.randrange(2))
                             for i in range(0, n, 2))
            rng.shuffle(edges)
            yield n, edges, tree


def gram_cases():
    yield 2, [(0, 0, 1), (1, 0, 1), (0, 1, 0), (1, 1, 0)], (1, 0)
    for i, case in enumerate(all_tiny()):
        if i % 43 == 0:
            yield case
    for n, edges, tree in random_cases():
        if n <= 6:
            yield n, edges, tree


def three_chains():
    # Diagonal matching and three directed chains sharing a common layer.
    # Each forward rectangle is complete before independently deleting edges.
    rng = Random(753197)
    for m, lengths in ((1, (1, 2, 2)), (2, (1, 1, 1)), (2, (1, 2, 1))):
        signs = [1]
        steps = []
        for count, sign in zip(lengths, [1, 1, -1]):
            start = len(signs)
            signs.extend([sign] * count)
            path = [0] + list(range(start, len(signs))) + [0]
            steps.extend(zip(path, path[1:]))
        n = 2 * m * len(signs)
        diag = [(i, i + 1, int(i < 2 * m or signs[i // (2 * m)] < 0))
                for i in range(0, n, 2)]
        arcs = [(2 * (m * a + i), 2 * (m * b + j) + 1, int(signs[a] > 0))
                for a, b in steps for i in range(m) for j in range(m)]
        for dropped in (0, 1, 2):
            holes = set(rng.sample(range(len(arcs)), dropped))
            edges = diag + [e for i, e in enumerate(arcs) if i not in holes]
            if dropped == 2:
                edges.pop(0)  # Also test loss of the designated diagonal matching.
            tree = None
            if m == 2 and n == 20:
                layers = [((u, u + 1), (u + 2, u + 3)) for u in range(0, n, 4)]
                tree = (layers[0], ((layers[1], layers[4]), (layers[2], layers[3])))
            yield n, edges, tree


def main():
    for group in (all_tiny, gram_cases, random_cases, three_chains):
        start = perf_counter()
        count = total = 0
        for n, edges, tree in group():
            total += check(n, edges, tree, group is gram_cases)
            count += 1
        print(group.__name__, count, "graphs,", total, "matchings,",
              round(perf_counter() - start, 3), "s", flush=True)


if __name__ == "__main__":
    main()
