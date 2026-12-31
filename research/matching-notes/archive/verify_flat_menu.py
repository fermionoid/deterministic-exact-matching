"""Compare both flat_menu modes with exhaustive simple-path linkages."""
from itertools import combinations, product
from random import Random

if __package__:
    from .flat_menu import menus
else:
    from flat_menu import menus


def _independent(sources, rules):
    # Enumerate all ordered choices of disjoint simple paths, allowing a
    # source to stay unused. No flow or flat algorithm from the solver.
    states = {(frozenset(), frozenset())}
    for s in sources:
        new = set(states)
        for used, ends in states:
            if s in used:
                continue
            stack = [(s, used | {s})]
            while stack:
                v, occupied = stack.pop()
                new.add((occupied, ends | {v}))
                for w, preds in rules.items():
                    if v in preds and w not in occupied:
                        stack.append((w, occupied | {w}))
        states = new
    return {ends for _, ends in states}


def _verify(sources, rules, ordinary, domains, checks, bad, alternatives):
    feasible = _independent(sources, rules)
    expected = set()
    args = sources, rules, ordinary, domains, checks, bad, alternatives
    for assignment in product(*domains):
        def ok(col, extra=()):
            points = tuple(assignment[i] if i >= 0 else ~i for i in col) + extra
            return len(set(points)) == len(points) and frozenset(points) in feasible

        if all(map(ok, checks)) and all(
                ok(x) and ok(y) and all(ok(x, (v,)) or ok(y, (v,))
                                        for v in bad & ordinary)
                for x, y in alternatives):
            expected.add(assignment)
    counts = []
    for force in (False, True):
        seen, got = set(), set()
        for box in menus(*args, force=force):
            assert isinstance(box, tuple) and len(box) == len(domains)
            assert box not in seen and all(isinstance(a, frozenset) and a and a <= b
                                           for a, b in zip(box, domains))
            seen.add(box)
            got.update(product(*box))
        assert got == expected, (args, force, got - expected, expected - got)
        counts.append(len(seen))
    return len(expected), counts[-1]


def _cases():
    # An invisible common obstruction at an internal entrance. The ordinary
    # sources on the boundary of H all pass the extension test.
    args = (0, 1, 2), {3: (0, 1), 4: (3,), 5: (3,)}, set(range(6))
    yield (*args, [{4}, {5}], [(0,), (1,)], set(range(6)), [((0,), (1,))])
    yield (*args, [{4, 5}, {0, 2}], [(0, 1)], set(range(6)), [((0,), (1,))])
    yield (*args, [{4, 5}], [(0, 0)], set(), [])
    yield (*args, [], [(~0, ~2)], set(range(6)), [((~0, ~2), ())])
    yield ((), {}, set(), [], [()], set(), [])
    yield ((7,), {31: (), 64: (7,)}, {7, 64}, [{31, 64}], [(0,)], {31}, [])
    # Sparse IDs, cycles, ordinary sources and a fixed nonordinary column.
    yield ((4, 8, 15), {16: (4, 8, 23), 23: (16, 15), 42: (4, 8, 15)},
           {4, 16, 23, 42}, [{16, 23}, {4, 42}], [(0, 1, ~15)],
           {4, 8, 15, 16, 23, 42}, [((0, ~8), (1, ~15))])

    rng = Random(15901)
    for _ in range(240):
        n = rng.randint(3, 7)
        d = rng.randint(2, min(4, n))
        V = set(range(n))
        sources = tuple(range(d))
        rules = {v: tuple(u for u in range(n) if u != v and rng.random() < .47)
                 for v in range(d, n)}
        feasible = _independent(sources, rules)

        def flat(A):
            # Extend an independent subset of A greedily to a basis of A.
            basis = set()
            for v in A:
                if frozenset(basis | {v}) in feasible:
                    basis.add(v)
            return basis | {v for v in V if frozenset(basis | {v}) not in feasible}

        rest = flat(rng.sample(sources, rng.randrange(d)))
        ordinary = V - rest
        bad = flat(rng.sample(range(n), rng.randint(1, n)))
        p = rng.randint(1, 3)
        domains = [set(rng.sample(range(n), rng.randint(1, min(4, n)))) for _ in range(p)]
        keys = list(range(p)) + [~v for v in range(n)]
        checks = [tuple(rng.sample(keys, rng.randint(0, d - 1))) for _ in range(3)]
        checks.append(tuple(range(min(p, d))))
        pairs = list(combinations(checks[:rng.randint(2, 3)], 2))
        yield sources, rules, ordinary, domains, checks, bad, pairs


if __name__ == "__main__":
    uniform = ((0, 1, 2), {v: (0, 1, 2) for v in range(3, 14)}, set(range(14)),
               [set(range(3, 14))] * 2, [(0, 1)], set(range(14)), [((0,), (1,))])
    assert any(all(len(part) > 1 for part in box)
               for box in menus(*uniform, force=True))
    cases = [_verify(*args) for args in _cases()]
    cases.append(_verify(*uniform))
    assert cases[0] == (0, 0) and cases[-1][0] == 110
    print(f"{len(cases)} instances, {sum(c[0] for c in cases)} assignments, "
          f"{sum(c[1] for c in cases)} hashed boxes")
