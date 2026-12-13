"""An exact check of a counterexample to arXiv:2604.01571v3, Theorem 1.2.

Run with Python 3.10+. No external packages are used.
"""

from collections import Counter
from itertools import combinations


GRAPH = (
    "BBBRRR.....",
    ".RBRRR.....",
    "BBBRRR.....",
    "...BBBRRRRR",
    "....RBRRRRR",
    "...BBBRRRRR",
    "RRR...BBBBR",
    "RRR...BBBBR",
    "RRR......RB",
    "RRR...BBBBR",
    "RRR...BBBBR",
)
WITNESS = (0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9)


def hall_slack(graph):
    """Minimum |N(S)| - |S| over 1 <= |S| <= n-2."""
    n = len(graph)
    neighbors = [{j for j, c in enumerate(row) if c != "."} for row in graph]
    return min(
        len(set().union(*(neighbors[i] for i in rows))) - size
        for size in range(1, n - 1)
        for rows in combinations(range(n), size)
    )


def matchings(graph, red, perm=()):
    if len(perm) == len(graph):
        if red == 0:
            yield perm
        return
    for j, color in enumerate(graph[len(perm)]):
        if j in perm or color == ".":
            continue
        need = red - (color == "R")
        if 0 <= need <= len(graph) - len(perm) - 1:
            yield from matchings(graph, need, perm + (j,))


def sign(perm):
    inversions = sum(a > b for i, a in enumerate(perm) for b in perm[i + 1 :])
    return (-1) ** inversions


def weighted_sum(perms, labels):
    """Leibniz expansion over Z[lambda], coefficients in increasing order."""
    n = len(labels)
    total = [0] * (n * (n - 1) // 2 + 1)
    for perm in perms:
        coeff = [sign(perm)]
        for a, exponent in zip(labels, perm):
            for _ in range(exponent):
                coeff = [a * x + y for x, y in zip(coeff + [0], [0] + coeff)]
        total = [x + y for x, y in zip(total, coeff)]
    return total


def det_coefficient(graph, labels, red, value):
    """Independent row DP on selected column subsets at lambda=value."""
    dp = {(0, 0): 1}
    for row, label in zip(graph, labels):
        nxt = Counter()
        for (used, count), weight in dp.items():
            for j, c in enumerate(row):
                if c == "." or (used >> j) & 1:
                    continue
                new_count = count + (c == "R")
                if new_count > red:
                    continue
                parity = (used >> (j + 1)).bit_count() % 2
                entry = (-1) ** parity * (value + label) ** j
                nxt[used | (1 << j), new_count] += weight * entry
        dp = nxt
    return dp.get(((1 << len(graph)) - 1, red), 0)


def check(condition, description):
    if not condition:
        raise AssertionError(description)


def main():
    n = len(GRAPH)
    check(all(len(row) == n and set(row) <= set("BR.") for row in GRAPH), "graph")
    left, right = hall_slack(GRAPH), hall_slack(tuple(zip(*GRAPH)))
    check(left >= 2 and right >= 2, "brace condition")
    print(f"minimum Hall slack on rows and columns = {left}, {right}")

    perms = list(matchings(GRAPH, 2))
    signs = Counter(map(sign, perms))
    check(WITNESS in perms and signs == {1: 96, -1: 96}, "witness and counts")
    print(f"exact-2 matchings = {len(perms)} (+{signs[1]}, -{signs[-1]})")
    print("witness =", WITNESS)

    labels = list(range(n))
    coeffs = weighted_sum(perms, labels)
    check(not any(coeffs), "symbolic identity")
    print(f"all {len(coeffs)} coefficients in Z[lambda] vanish")
    for value in (-5, 0, 1, 11, 127):
        check(det_coefficient(GRAPH, labels, 2, value) == 0, "independent DP")

    labels[0], labels[1] = labels[1], labels[0]
    new_coeffs = weighted_sum(perms, labels)
    check(sum(new_coeffs) == det_coefficient(GRAPH, labels, 2, 1) != 0, "row labels")
    print("swapping row labels 0 and 1 gives a nonzero value at lambda=1")


if __name__ == "__main__":
    main()
