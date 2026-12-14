"""Independent finite checks for small-support.md. Keep assertions enabled."""
from itertools import combinations, product
from small_support import Sums
from test_small_support import exhaustive, verify


def pair_example():
    # 0,1 in Z and Z/3 have exactly the same pair relations.
    for a, b, c, d in product(range(2), repeat=4):
        assert (a+b == c+d) == ((a+b-c-d) % 3 == 0)
    # These two labelings give different answers to avoiding {0,1}.
    e = [(i, j, (int((i-j) % 3 == 1),)) for i, j in product(range(3), repeat=2)]
    b = [(0,), (1,)]
    assert exhaustive(3, e, (0,)) == {(0,), (1,), (3,)}
    assert exhaustive(3, e, (3,)) == {(0,), (1,)}
    assert Sums((0,)).model(b)[0].orders == (4,)
    assert Sums((3,)).model(b)[0].orders == (3,)
    verify((0,), 3, e, b, 3)
    verify((3,), 3, e, b, 3)
    print("Pair relations agree. Integer sums 0,1,3 and mod-three sums 0,1 verified.")


def main():
    pair_example()
    checked = 0
    for orders, labels in [((0,), [(0,), (1,), (-5,)]),
                           ((2, 2), list(product(range(2), repeat=2))),
                           ((0, 3), [(0, 0), (0, 1), (2, 1)])]:
        for entries in product(labels, repeat=4):
            # Two independent switches have four assignments, including one
            # that need not be among the sampled one-cycle changes.
            e = [(i, i, label) for i in range(2) for label in entries[2*i:2*i+2]]
            actual = sorted(exhaustive(2, e, orders))
            for k in (len(actual), len(actual)-1):
                for b in combinations(actual, k):
                    verify(orders, 2, e, b)
                    checked += 1
    print("Two independent switches, full support or one omitted", checked)


if __name__ == "__main__":
    main()
