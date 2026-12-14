"""Independent finite check of the five-pair argument, standard library only.

A triangle on three reference pairs is a replacement by a six-cycle.
Every other edge on the cycle belongs to the reference matching. Pick one
replacement for each of the ten triples. We test the union of the chosen
edges, without any assumption on the degrees or orientations of its stars.
"""
from collections import Counter
from itertools import combinations, permutations, product


def edge(x, y):
    return (min(x, y), max(x, y))


def replacements(triple):
    """A pair uses one end going forward and the other coming back."""
    for bits in product((0, 1), repeat=3):
        out = [2*i+b for i, b in zip(triple, bits)]
        yield frozenset(edge(out[j], out[(j+1) % 3] ^ 1) for j in range(3))


def opposite(edges):
    return frozenset(edge(u ^ 1, v ^ 1) for u, v in edges)


def inspect_five():
    triples = list(combinations(range(5), 3))
    choices = [list(replacements(t)) for t in triples]
    diagrams = set()
    stats = Counter()

    def visit(i, used):
        if i == len(choices):
            stats["lists"] += 1
            if used in diagrams:
                return
            diagrams.add(used)
            # Each triple has one or two realizations. If there are two,
            # they share an edge, so a four-cycle takes one to the other.
            # A selected witness has gain 1. Thus both have gain 1.
            counts = Counter()
            for options in choices:
                fits = [x for x in options if x <= used]
                assert len(fits) in (1, 2)
                if len(fits) == 2:
                    assert len(fits[0] & fits[1]) == 1
                for r in (fits[0], fits[-1]):
                    counts.update(r)
            # Reference weights can be normalized to 0. Twenty gains of
            # 1 cannot sum to 0 modulo 3, yet every edge occurs thrice.
            assert set(counts) == set(used)
            assert set(counts.values()) == {3} and len(counts) == 20
            assert 2*len(triples) % 3 == 2
            return

        blocked = opposite(used)
        for r in choices[i]:
            if r.isdisjoint(blocked):
                visit(i+1, used | r)

    visit(0, frozenset())
    stats["diagrams"] = len(diagrams)
    return dict(stats)


def inspect_sharpness():
    # In a K_3,3 one pin still admits both labels, while two determine a PM.
    values = {}
    for p in permutations(range(3)):
        values[frozenset(enumerate(p))] = sum(
            (j-i) % 3 == 1 for i, j in enumerate(p)
        ) % 3
    assert Counter(values.values()) == {0: 3, 1: 3}
    for m in values:
        for size in range(3):
            for pins in combinations(m, size):
                found = {v for n, v in values.items() if set(pins) <= n}
                assert found == ({0, 1} if size < 2 else {values[m]})
    return dict(Counter(values.values()))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions to run this check.")
    print("K3,3 residues", inspect_sharpness())
    print("Five reference pairs", inspect_five())
