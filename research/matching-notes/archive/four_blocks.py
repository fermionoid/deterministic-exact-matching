"""Exact matching on full red/blue 2-by-2 blocks with arbitrary external arcs.

An edge (u, i, v, j, c) joins left port i of block u to right port j of
block v. Colours are 0 (blue) and 1 (red). Inside every block all four
edges are present, with colour int(i != j). Pass only external edges to
find_matching. Run this file directly for independent small-instance checks.
"""


def _cycle_red(walk):
    return sum(edge[4] + (walk[k-1][3] != edge[1])
               for k, edge in enumerate(walk))


def _shorten(walk):
    """Split at a repeated block and keep the odd part until simple."""
    while True:
        first = {}
        for k, (u, _, _, _, _) in enumerate(walk):
            if u in first:
                j = first[u]
                part = walk[j:k]
                # Splitting changes the sum of the two corner costs by an
                # even number. Each part changes only one of its corners.
                # Its odd red and blue totals therefore cannot increase
                # beyond the corresponding odd totals of the original.
                walk = part if _cycle_red(part) % 2 else walk[k:] + walk[:j]
                break
            first[u] = k
        else:
            return walk


def _odd_cycle(m, outgoing, target):
    """Find a budget-feasible odd closed walk and simplify it."""
    blue = 2*m - target
    for start in range(m):
        # Future transition costs depend on the incoming edge only
        # through its head (block, right port). The starting left port
        # suffices to charge the last corner at closure.
        for port in (0, 1):
            layer = {}
            for edge in outgoing[start]:
                _, i, v, j, c = edge
                if i == port:
                    layer[(v, j, c)] = (None, edge)
            for length in range(1, m+1):
                if not layer:
                    break
                following = {}
                for (u, incoming, red), path in layer.items():
                    if u == start:
                        total = red + (incoming != port)
                        if total % 2 and total <= target and 2*length-total <= blue:
                            walk = []
                            while path is not None:
                                path, edge = path
                                walk.append(edge)
                            return _shorten(walk[::-1])
                    if length == m:
                        continue
                    for edge in outgoing[u]:
                        _, i, v, j, c = edge
                        value = red + c + (incoming != i)
                        # Exactly 2*(length+1)-1 colours are charged so far.
                        if value <= target and 2*length+1-value <= blue:
                            following[(v, j, value)] = (path, edge)
                layer = following
    return None


def find_matching(m, external, target):
    """Return 2*m edge tuples in left-port order, or None if impossible.

    Blocks are numbered 0..m-1. Arbitrary parallel external edges are
    allowed. An edge tuple in the answer specifies any copy of that edge.
    """
    if not isinstance(m, int) or m < 0 or not isinstance(target, int):
        raise ValueError("expected a nonnegative block count and an integer target")
    outgoing = [[] for _ in range(m)]
    for u, i, v, j, c in external:
        if not (isinstance(u, int) and isinstance(v, int)
                and 0 <= u < m and 0 <= v < m and u != v
                and i in (0, 1) and j in (0, 1) and c in (0, 1)):
            raise ValueError("invalid external edge")
        outgoing[u].append((u, i, v, j, c))
    if target < 0 or target > 2*m:
        return None
    cycle = _odd_cycle(m, outgoing, target) if target % 2 else []
    if cycle is None:
        return None

    result = list(cycle)
    used = set()
    for k, (u, i, _, _, _) in enumerate(cycle):
        incoming = cycle[k-1][3]
        used.add(u)
        result.append((u, 1-i, u, 1-incoming, int(i != incoming)))
    pairs = (target - _cycle_red(cycle)) // 2
    for u in range(m):
        if u not in used:
            c = int(pairs > 0)
            result.extend([(u, 0, u, c, c), (u, 1, u, 1-c, c)])
            pairs -= c
    return tuple(sorted(result))


def _check(m, external):
    """Brute-force row-by-row assignments, merging equal used-column masks."""
    rows = [[] for _ in range(2*m)]
    allowed = set(external)
    for u in range(m):
        for i in range(2):
            for j in range(2):
                allowed.add((u, i, u, j, int(i != j)))
    for u, i, v, j, c in allowed:
        rows[2*u+i].append((1 << (2*v+j), c))
    dp = {0: 1}
    for row in rows:
        nxt = {}
        for mask, counts in dp.items():
            for bit, c in row:
                if not mask & bit:
                    nxt[mask | bit] = nxt.get(mask | bit, 0) | (counts << c)
        dp = nxt
    possible = dp[(1 << (2*m))-1]
    for target in range(2*m+1):
        match = find_matching(m, external, target)
        assert (match is not None) == bool((possible >> target) & 1), (m, external, target)
        if match is not None:
            assert all(e in allowed for e in match)
            assert [2*e[0]+e[1] for e in match] == list(range(2*m))
            assert sorted(2*e[2]+e[3] for e in match) == list(range(2*m))
            assert sum(e[4] for e in match) == target


def _self_test():
    from itertools import product
    from random import Random

    _check(0, [])
    _check(1, [])
    assert find_matching(1, [], -1) is None and find_matching(1, [], 3) is None
    # Two visits to block 0. Check both colour budgets after splicing.
    for bits in product(range(2), repeat=12):
        walk = [(u, bits[3*k], v, bits[3*k+1], bits[3*k+2])
                for k, (u, v) in enumerate(((0, 1), (1, 0), (0, 2), (2, 0)))]
        red = _cycle_red(walk)
        if red % 2:
            short = _shorten(walk)
            value = _cycle_red(short)
            assert value % 2 and value <= red and 2*len(short)-value <= 8-red
            assert len(short) == len({e[0] for e in short}) == 2
    # Every pair of opposite blocks has eight possible external positions.
    positions = [(u, i, 1-u, j) for u, i, j in product(range(2), repeat=3)]
    for colours in product((None, 0, 1), repeat=8):
        _check(2, [pos + (c,) for pos, c in zip(positions, colours) if c is not None])
    print("two blocks: 6561 graphs, all targets and witnesses checked")
    rng = Random(41439)
    count = 0
    for m in range(3, 7):
        for trial in range(60):
            edges = []
            density = (trial % 6 + 1) / 8
            for u, v in product(range(m), repeat=2):
                if u != v:
                    for i, j in product(range(2), repeat=2):
                        if rng.random() < density:
                            edges.append((u, i, v, j, rng.randrange(2)))
                            if rng.randrange(5) == 0:
                                edges.append((u, i, v, j, rng.randrange(2)))
            _check(m, edges)
            count += 1
    print("three to six blocks:", count, "random multigraphs, all targets and witnesses checked")


if __name__ == "__main__":
    _self_test()
