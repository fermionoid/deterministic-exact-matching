"""Additional exact checks against raw matching enumeration, fixed-group.md."""
from itertools import product
from random import Random

from fixed_group import Group
from test_fixed_group import check, random_graph


def main():
    cases = labels = 0
    for orders in ((5,), (2, 3), (2, 2), (2, 2, 2)):
        g = Group(orders)
        values = [None]+sorted(g.full)
        for labels4 in product(values, repeat=4):
            edges = [(i//2, i % 2, x) for i, x in enumerate(labels4) if x is not None]
            labels += check(g, 2, edges, True)
            cases += 1
    print("Two-row inputs and attainable labels", cases, labels)
    rng = Random(141241)
    samples = 0
    for orders in ((5,), (7,), (2, 4), (3, 3), (4, 3), (2, 2, 2, 2)):
        g = Group(orders)
        for _ in range(28):
            n = rng.randrange(3, 6)
            edges = random_graph(rng, orders, n)
            check(g, n, edges, True)
            samples += 1
    print("Larger instances checked at every budget", samples)


if __name__ == "__main__":
    main()
