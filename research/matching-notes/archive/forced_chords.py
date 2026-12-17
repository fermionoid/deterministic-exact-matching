"""Test odd subdivisions forcing all prescribed same-side chords at the midpoint."""
from random import Random


def pairing(k, rng):
    out = []
    for side in range(2):
        v = list(range(side, 2*k, 2))
        rng.shuffle(v)
        out.extend(zip(v[::2], v[1::2]))
    return out


def lengths(k, j):
    # Subdivide edge j by 2*t internal vertices.
    return k-1 if j % 2 == 0 else (1 if j == 2*k-1 else k+1)


def linear_pairs(k, rng):
    order = list(range(k))
    rng.shuffle(order)
    left = [(2*u, 2*v) for u, v in zip(order[::2], order[1::2])]
    # R_{b-1} -- R_{a'-1}, where the next pair starts at a'.
    right = [((v-1) % (2*k), (u-1) % (2*k))
             for (_, v), (u, _) in zip(left, left[1:]+left[:1])]
    return left+right


def check_chords(k, chords, linear=False):
    # Edge IDs below 2*k refer to paths covering both end terminals.
    # The others are the prescribed chords. Recursion chooses a partner
    # of the first remaining terminal in the unweighted compressed graph.
    N = 2*k
    edges = [(i, (i+1) % N) for i in range(N)] + chords
    neigh = [[] for _ in range(N)]
    for i, (a, b) in enumerate(edges):
        neigh[a].append((b, i))
        neigh[b].append((a, i))

    def walk(remaining, selected):
        if not remaining:
            yield selected
        else:
            v = min(remaining)
            for w, i in neigh[v]:
                if w in remaining:
                    yield from walk(remaining - {v, w}, selected | {i})

    # Materialize the expanded graph. Compute each cost from the actual
    # alternating colors, with no use of the modular argument.
    paths = []
    next_vertex = N
    for j in range(N):
        t = (k if j == N-1 else 0) if linear else lengths(k, j)
        nodes = [j] + list(range(next_vertex, next_vertex+2*t)) + [(j+1) % N]
        next_vertex += 2*t
        paths.append([(u, v, (j+h) % 2) for h, (u, v) in
                      enumerate(zip(nodes, nodes[1:]))])
    assert next_vertex == (4*k if linear else 4*k*k)
    total, hits = 0, []
    for sol in walk(set(range(N)), set()):
        matching = [(*edges[i], 1) for i in sol if i >= N]
        for j, path in enumerate(paths):
            matching.extend(path[int(j not in sol)::2])
        assert sorted(v for e in matching for v in e[:2]) == list(range(next_vertex))
        red = sum(e[-1] for e in matching)
        if red == next_vertex//4:
            hits.append(sol)
        total += 1
    assert hits == [set(range(N, N+k))]
    return total


def grid_pairs(s):
    # Each cell has four ports. Use one distinct port per incident grid edge.
    # Pair the remaining outside ports in their global order.
    def base(i, j):
        return 4*(s*i+j)
    pairs = []
    for i in range(s):
        for j in range(s):
            if i+1 < s:
                pairs.append((base(i, j)+1, base(i+1, j)))
            if j+1 < s:
                pairs.append((base(i, j)+3, base(i, j+1)+2))
    used = {v for p in pairs for v in p}
    free = sorted(set(range(4*s*s))-used)
    pairs.extend(zip(free[::2], free[1::2]))
    assert sorted(v for p in pairs for v in p) == list(range(4*s*s))
    return pairs


def verify_balanced(s):
    pairs = grid_pairs(s)
    checked = 0
    # Weighted centroid in a putative union tree selects a balanced subset.
    for mask in range(1 << len(pairs)):
        size = bin(mask).count("1")
        if not len(pairs) <= 3*size <= 2*len(pairs):
            continue
        chosen = [False]*(4*s*s)
        for j, (u, v) in enumerate(pairs):
            if (mask >> j) & 1:
                chosen[u] = chosen[v] = True
        transitions = sum(chosen[i] != chosen[i-1] for i in range(len(chosen)))
        assert 4*transitions >= s
        checked += 1
    return checked


if __name__ == "__main__":
    rng = Random(94011)
    count = 0
    for k in range(2, 13, 2):
        for _ in range(25):
            count += check_chords(k, pairing(k, rng))
    print("150 midpoint instances, expanded matchings:", count)
    count = sum(check_chords(k, linear_pairs(k, rng), linear=True)
                for k in range(2, 15, 2) for _ in range(25))
    print("175 linear instances, expanded matchings:", count)
    print("balanced subsets checked at s=2,3:", verify_balanced(2), verify_balanced(3))
