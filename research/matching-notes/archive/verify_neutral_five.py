"""Independent finite checks for neutral_five.md, using only Python's stdlib.

Bits 0..4 are a,b,x,y,v.  The original graph is checked by enumerating
perfect matchings on induced vertex sets.  Gadget checks enumerate subsets
of their edge lists, including each allowed state of their private vertices.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from random import Random


A, B, X, Y, V, H, K = (1 << i for i in range(7))
LABELS = A | B | X | Y | V
TARGET = A | B | X | Y


def support(n, edges):
    """All signed fees on each exact set of external labels; subtract rest."""
    adj = [[] for _ in range(n + 5)]
    for i, j, fee in edges:
        assert i != j
        adj[i].append((1 << j, fee))
        adj[j].append((1 << i, fee))

    @lru_cache(None)
    def covers(mask):
        if not mask:
            return {0}
        bit = mask & -mask
        rest = mask ^ bit
        return {fee + other
                for j, fee in adj[bit.bit_length() - 1] if j & rest
                for other in covers(rest ^ j)}

    core = ((1 << n) - 1) << 5
    if len(covers(core)) != 1:
        return None
    base, = covers(core)
    return [{cost - base for cost in covers(core | mask)}
            for mask in range(32)]


@lru_cache(None)
def gadget_states(edges):
    """Keep all feasible edge subsets, even those with equal label and cost."""
    private = 0
    for u, v, _ in edges:
        private |= (u | v) & ~LABELS
    assert private in (0, H | K)
    output = []
    for mask in range(1 << len(edges)):
        used = cost = 0
        for i, (u, v, w) in enumerate(edges):
            if (mask >> i) & 1:
                if used & (u | v):
                    break
                used |= u | v
                cost += w
        else:
            if (used & private) == private:
                output.append((used & LABELS, cost, mask))
    return tuple(output)


def audit(table, edges, labels, w, mixed, name, counts):
    """Check safety, target, rest and a mixed pair, including port aliasing."""
    states = gadget_states(edges)
    available = set()
    for label_set, fee, edge_mask in states:
        assert fee in table[label_set], (name, edges, edge_mask, table, fee)
        if any(cost and (edge_mask >> i) & 1
               for i, (_, _, cost) in enumerate(edges)):
            assert label_set & (A | B) or label_set & (Y | V) == (Y | V)
        available.add((label_set, fee))
    assert {(0, 0), (labels, w), (mixed, 0)} <= available, (name, table)
    counts[name] += 1
    counts["gadget edge subsets checked"] += len(states)
    if name.startswith("five"):
        # Identify y and v.  Each retained state still has its recorded
        # physical preimage; a repeated endpoint is not permitted.
        folded = {(s & ~V | (Y if s & V else 0), c)
                  for s, c in available if (s & (Y | V)) != (Y | V)}
        assert {(0, 0), (X | Y, 0), (labels, w)} <= folded
        counts["folded states checked"] += len(folded)


def check(table, counts):
    assert table[0] == table[X | V] == {0}
    assert table[X | Y] in (set(), {0}) and len(table[Y | V]) <= 1
    counts["accepted graphs"] += 1
    if any(len(values) > 1 for values in table):
        counts["graphs with multiple fees"] += 1
    for w in table[TARGET]:
        counts["four-label targets"] += 1
        if table[X | Y]:
            ok = False
            for u, v, j, k in ((A, B, X, Y), (A, X, B, Y), (A, Y, B, X)):
                for c in table[u | v]:
                    if w - c in table[j | k]:
                        edges = ((u, v, c), (j, k, w - c))
                        if (u | v) != A | B:
                            edges += ((X, Y, 0),)
                        audit(table, edges, TARGET, w, X | Y, "direct", counts)
                        ok = True
            assert ok
            continue

        found = set()
        for a, b in ((A, B), (B, A)):
            for u in table[a | X]:
                if w - u in table[b | Y] & table[b | X | Y | V]:
                    found.add(1)
                    audit(table, ((a, X, u), (b, Y, w - u), (X, V, 0)),
                          TARGET, w, X | V, "five case 1", counts)
                for z, d in product(table[b | X], table[Y | V]):
                    if u + z + d != w or z + d not in table[b | Y]:
                        continue
                    if u + d not in table[a | X | Y | V]:
                        continue
                    found.add(2)
                    edges = ((H, K, 0), (H, b, z), (H, V, 0), (K, X, 0),
                             (K, Y, d), (a, X, u))
                    audit(table, edges, TARGET, w, X | V, "five case 2", counts)
        assert found, (w, table)
        counts["case coverage " + "+".join(map(str, sorted(found)))] += 1
        if len(table[TARGET]) > 1:
            counts["five targets with multiple fees"] += 1

    for a in (A, B):
        for w in table[a | X]:
            audit(table, ((a, X, w), (X, V, 0)), a | X, w, X | V,
                  "single row", counts)
    for w in table[A | B]:
        if w in table[A | B | X | V]:
            audit(table, ((A, B, w), (X, V, 0)), A | B, w, X | V,
                  "two rows jointly", counts)
            continue
        ok = False
        for a, b in ((A, B), (B, A)):
            for u in table[a | X]:
                if w - u in table[b | V]:
                    edges = ((H, K, 0), (H, X, 0), (K, V, 0),
                             (K, a, u), (H, b, w - u))
                    audit(table, edges, A | B, w, X | V, "two rows split", counts)
                    ok = True
        assert ok, (w, table)


def exhaustive():
    # Any labelled four-vertex core with a fixed perfect matching, and one
    # arbitrary incident edge at each external label. Vertex potentials give
    # signed weights, including nonzero charges for yv. All 4**5 assignments.
    extras = ((5, 7), (5, 8), (6, 7), (6, 8))
    potentials = (4, -7, 3, -3, -3, 5, -2, 0, 6)
    for mask in range(16):
        base = [(5, 6), (7, 8)]
        base.extend(pair for i, pair in enumerate(extras) if (mask >> i) & 1)
        for ports in product(range(5, 9), repeat=5):
            yield 4, [(i, j, potentials[i] + potentials[j])
                      for i, j in base + list(enumerate(ports))]

    # No internal vertices. Each of the other eight possible edges may be
    # absent or have either sign; xv is compulsory and xy optional, both zero.
    free = [p for p in combinations(range(5), 2) if p not in ((2, 3), (2, 4))]
    for fees in product((None, -2, 3), repeat=len(free)):
        edges = [(i, j, w) for (i, j), w in zip(free, fees) if w is not None]
        edges.append((2, 4, 0))
        yield 0, edges
        yield 0, edges + [(2, 3, 0)]


def sampled(samples=5000):
    rng = Random(20261212)
    for _ in range(samples):
        n = rng.choice((2, 4, 6, 8))
        core = range(5, n + 5)
        edges = [(i, i + 1, rng.randrange(-6, 7)) for i in core if i % 2]
        edges.extend((i, j, rng.randrange(-6, 7))
                     for i, j in combinations(core, 2)
                     if (i % 2 == 0 or j != i + 1) and rng.random() < .26)
        # Choose one concrete port each, and allow arbitrary parallel row
        # incidences. The row charges are independent of all port charges.
        s = rng.choice(range(5, n + 5, 2))
        edges.extend(((2, s, 0), (3, rng.choice(core), 0), (4, s + 1, 0)))
        for row in (0, 1):
            edges.extend((row, rng.choice(core), rng.randrange(-9, 10))
                         for _ in range(rng.randrange(1, 5)))
        # Normalize xv and, if present, xy by changing one terminal cost
        # apiece. Only graphs with the stated support hypotheses are used.
        initial = support(n, edges)
        if initial is None or len(initial[X | V]) != 1 or len(initial[X | Y]) > 1:
            yield n, edges
            continue
        correction = {4: next(iter(initial[X | V])), 3: next(iter(initial[X | Y]), 0)}
        yield n, [(i, j, w - correction.get(i, 0)) for i, j, w in edges]


def main():
    total = Counter()
    for family in (exhaustive, sampled):
        counts = Counter()
        for n, edges in family():
            counts["inputs"] += 1
            table = support(n, edges)
            if (table is None or table[X | V] != {0}
                    or table[X | Y] - {0} or len(table[Y | V]) > 1):
                continue
            try:
                check(table, counts)
            except AssertionError:
                print("Counterexample", n, edges, table)
                raise
        print(family.__name__, dict(sorted(counts.items())))
        total.update(counts)
    for key in ("case coverage 1", "case coverage 2", "five targets with multiple fees",
                "direct", "single row", "two rows jointly", "two rows split"):
        assert total[key], key
    print("total", dict(sorted(total.items())))


if __name__ == "__main__":
    main()
