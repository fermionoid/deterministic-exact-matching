"""Check simultaneous stabilization on chains of complete bipartite switches.

Each cluster has w inputs and w outputs, a zero diagonal and one arc per
ordered pair. Joins are the identity with zero cost. Enumerate every
permutation on each chosen pair of subsets. This special family checks the
table argument, not the directed grid or exterior-potential theorems.
"""

from collections import Counter
from itertools import combinations, permutations
from random import Random


def check_chain(matrices, q, xor):
    w = len(matrices[0])
    subsets = {t: list(combinations(range(w), t)) for t in range(1, w)}

    def add(a, b):
        return a ^ b if xor else (a + b) % q

    def total(values):
        result = 0
        for value in values:
            result = add(result, value)
        return result

    def single(matrix):
        return {
            (left, right): {
                total(matrix[i][j] for i, j in zip(left, order))
                for order in permutations(right)
            }
            for sets in subsets.values()
            for left in sets
            for right in sets
        }

    def compose(a, b):
        return {
            (left, right): {
                add(x, y)
                for mid in subsets[len(left)]
                for x in a[left, mid]
                for y in b[mid, right]
            }
            for left, right in a
        }

    current = single(matrices[0])
    for step in range(1, 2 * q * (w - 1) + 2):
        left, right = matrices[2 * step - 1 : 2 * step + 1]
        new = compose(compose(single(left), current), single(right))
        assert all(current[key] <= new[key] for key in current)
        for sets in subsets.values():
            sizes = [(len(current[i, j]), len(new[i, j])) for i in sets for j in sets]
            assert min(b for _, b in sizes) >= max(a for a, _ in sizes)
        if new == current:
            # In this model the star rooted at track zero is a spanning tree.
            potential = right[0]
            for start, end in current:
                incoming = total(potential[i] for i in start)
                outgoing = total(potential[i] for i in end)
                delta = add(outgoing, incoming if xor else -incoming)
                assert delta in current[start, end]
            return step
        current = new
    raise AssertionError("No simultaneous stationary step")


def main():
    rng = Random(212012)
    for w, q, name in [(3, 2, "Z2"), (4, 3, "Z3"), (4, 4, "Z4"), (4, 4, "V4")]:

        def matrix(w=w, q=q):
            # One quarter of the clusters are forced to be all zero.
            allowed = rng.choice([range(q), range(1), range(q), range(q)])
            return [
                [rng.choice(allowed) if i != j else 0 for j in range(w)]
                for i in range(w)
            ]

        counts = Counter()
        for _ in range(500):
            matrices = [matrix() for _ in range(4 * q * (w - 1) + 3)]
            counts[check_chain(matrices, q, name == "V4")] += 1
        print(name, sorted(counts.items()))


if __name__ == "__main__":
    main()
