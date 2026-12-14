"""Finite checks of the hexagon theorem, the two-query rule and its witnesses.

The independent oracle enumerates perfect matchings directly. Its coordinates
come from a traversal of the adjacency graph, checking every incident step.
"""

from itertools import combinations, product
from random import Random

from hexagon import coordinates, realize, solve, strip_queries


def all_matchings(n, edges):
    def visit(free, selected):
        if not free:
            yield frozenset(selected)
            return
        i = min(free)
        for edge in edges:
            u, v, _ = edge
            if u == i and v in free:
                yield from visit(free-{u, v}, selected+[edge])
    return list(visit(set(range(n)), []))


def one_cycle(first, second):
    touched = first ^ second
    reached = {min(touched)[0]}
    old = set()
    while old != reached:
        old = reached.copy()
        for u, v, _ in touched:
            if u in reached or v in reached:
                reached.update((u, v))
    return len(reached) == len(touched)


def examine(n, edges, a, b, exercise=False):
    family = all_matchings(n, edges)
    if not family:
        return False
    costs = {m: sum(e[2] for e in m) for m in family}
    start = min(family, key=costs.get)
    finish = max(family, key=costs.get)
    delta = {0: (0, 0), a: (1, 0), b: (0, 1), a+b: (1, 1)}
    pos = {start: (0, 0)}
    queue = [start]
    while queue:
        src = queue.pop()
        x, y = pos[src]
        for dst in family:
            if src == dst or not one_cycle(src, dst):
                continue
            step = costs[dst]-costs[src]
            if abs(step) not in delta:
                return False
            dx, dy = delta[abs(step)]
            sign = 1 if step > 0 else -1
            new = (x+sign*dx, y+sign*dy)
            if dst not in pos:
                pos[dst] = new
                queue.append(dst)
            else:
                assert pos[dst] == new
    assert len(pos) == len(family)
    assert all(coordinates(start, m, a, b) == pos[m] for m in family)
    lo = min(family, key=lambda m: pos[m][0]-pos[m][1])
    hi = max(family, key=lambda m: pos[m][0]-pos[m][1])
    left, right = (pos[m][0]-pos[m][1] for m in (lo, hi))
    u, v = pos[finish]
    expected = {(x, y) for x in range(u+1) for y in range(v+1) if left <= x-y <= right}
    assert set(pos.values()) == expected
    for x, y in expected:
        extra = hi if x-y > max(0, u-v) else lo
        witness = realize(start, finish, u, v, a, b, x, y, extra)
        assert pos[witness] == (x, y)
    if exercise:
        for z in range(costs[start]-1, costs[finish]+2):
            result = solve(n, edges, z, a, b)
            if z in costs.values():
                assert result in costs and costs[result] == z
            else:
                assert result is None
    return True


def query_check(top):
    """Independently project every admissible strip in a range of rectangles."""
    count = 0
    for a, b in ((1, 3), (2, 3), (3, 7), (5, 6), (4, 10)):
        for u, v in product(range(top+1), repeat=2):
            for lower in range(-v, min(0, u-v)+1):
                for upper in range(max(0, u-v), u+1):
                    attainable = {a*x+b*y for x in range(u+1) for y in range(v+1)
                                  if lower <= x-y <= upper}
                    for z in range(a*u+b*v+1):
                        queries = strip_queries(z, u, v, a, b)
                        assert len(queries) <= 2
                        for x, y, h in queries:
                            assert a*x+b*y == z
                            assert abs(h) <= min(u, v)
                            assert (h == 0 and min(0, u-v) <= x-y <= max(0, u-v)
                                    or h > 0 and x-y == max(0, u-v)+h
                                    or h < 0 and x-y == min(0, u-v)+h)
                        assert any(lower <= x-y <= upper for x, y, h in queries) == (z in attainable)
                        count += 1
    return count


def main():
    total = good = 0
    for mask in product((None, 0, 1, 3, 4), repeat=6):
        edges = [(u, v, c) for (u, v), c in zip(combinations(range(4), 2), mask) if c is not None]
        total += 1
        good += int(examine(4, edges, 1, 3))
    print("K4 tested / feasible promised", total, good)
    rng = Random(140042)
    sampled = 0
    for n in (6, 8, 10):
        for _ in range(160):
            edges = [(i, i+1, 0) for i in range(0, n, 2)]
            edges += [(i, j, rng.choice((0, 1, 3, 4))) for i, j in combinations(range(n), 2)
                      if i//2 != j//2 and rng.random() < 0.24]
            sampled += int(examine(n, sorted(edges), 1, 3, True))
    print("Random feasible promised inputs tested with witness search", sampled)
    print("Rectangle / strip / target checks", query_check(9))


if __name__ == "__main__":
    main()
