"""Independent small structural tests for port_network.md, Python 3.9+."""
from itertools import permutations, product
from random import Random


def expand(width, tails, seed):
    rng = Random(seed)
    k = 1 + max(max(pair) for pair in tails)
    layers = k
    steps = []
    for i, (u, v) in enumerate(tails):
        L = width+1+(i % 2)
        path = [u]+list(range(layers, layers+L))+[v]
        steps.extend((i, s, t, h) for h, (s, t) in enumerate(zip(path, path[1:])))
        layers += L
    n = layers*width
    left, right = list(range(n)), list(range(n))
    rng.shuffle(left)
    rng.shuffle(right)
    diag = [(left[i], right[i], -1, -1, True) for i in range(n)]
    E = list(diag)
    for i, s, t, h in steps:
        perm = list(range(width))
        rng.shuffle(perm)
        for j in range(width):
            for offset in (0, 1):
                x = left[width*s+j]
                y = right[width*t+perm[(j+offset) % width]]
                E.append((x, y, i, h, not offset))
                if rng.randrange(12) == 0:
                    E.append((x, y, i, h, False))
    order = list(range(len(E)))
    rng.shuffle(order)
    inverse = {x: i for i, x in enumerate(order)}
    truth = {frozenset(inverse[t*width+j] for j in range(width)) for t in range(layers)}
    return n, [E[i] for i in order], truth, k


def graph(n, E, ids):
    adj = [[] for _ in range(2*n)]
    for e in ids:
        x, y = E[e][:2]
        adj[x].append((y+n, e))
        adj[y+n].append((x, e))
    return adj


def short_rank(n, E, h):
    # Rank mod 2 is a lower bound on the rational rank of the signed cycles.
    adj = graph(n, E, range(len(E)))
    basis = {}
    for root in range(n):
        def walk(u, vertices, mask, length):
            for v, e in adj[u]:
                if v < root or mask >> e & 1:
                    continue
                z = mask | (1 << e)
                if v == root:
                    while z:
                        j = z.bit_length()-1
                        if j not in basis:
                            basis[j] = z
                            break
                        z ^= basis[j]
                elif length+1 < h and not (vertices >> v & 1):
                    walk(v, vertices | (1 << v), z, length+1)
        walk(root, 1 << root, 0, 0)
    return len(basis)


def face(n, E, base, costs):
    # An edge is optimal iff the cheapest alternating cycle through it has cost 0.
    owner = {E[e][1]: E[e][0] for e in base}
    origin = {E[e][0]: costs[e] for e in base}
    assert len(origin) == len(owner) == n
    arcs = [(x, owner[y], costs[e]-origin[x]) for e, (x, y, *_) in enumerate(E)]
    dist = [[10**8]*n for _ in range(n)]
    for i, j, c in arcs:
        dist[i][j] = min(dist[i][j], c)
    for k in range(n):
        for row in dist:
            t = row[k]
            if t < 10**6:
                for j, d in enumerate(dist[k]):
                    if t+d < row[j]:
                        row[j] = t+d
    assert all(dist[i][i] == 0 for i in range(n))
    return {e for e, (i, j, c) in enumerate(arcs) if c+dist[j][i] == 0}


def components(adj):
    comp = {}
    for v in range(len(adj)):
        if v in comp:
            continue
        todo = [v]
        comp[v] = v
        for u in todo:
            for x, e in adj[u]:
                if x not in comp:
                    comp[x] = v
                    todo.append(x)
    return comp


def infer(n, E, EF):
    # The last three fields of each edge are hidden here.
    pairs = [(x, y) for x, y, *_ in E]
    adj = graph(n, pairs, EF)
    diag = {edges[0][1] for edges in adj[:n] if len(edges) == 1}
    active = {v for v in range(2*n) if len(adj[v]) > 1}
    for x in range(n):
        if x in active:
            candidates = [e for e, (u, v) in enumerate(pairs)
                          if x == u and v+n in active and e not in EF]
            assert len(candidates) == 1
            diag.add(candidates[0])
    assert len(diag) == n
    parts = components(graph(n, pairs, set(range(len(E)))-diag))
    layers = {}
    for e in diag:
        x, y = pairs[e]
        layers.setdefault((parts[x], parts[y+n]), set()).add(e)
    return {frozenset(L) for L in layers.values()}


def structural_test(m, tails, seed):
    n, E, truth, k = expand(m, tails, seed)
    assert len(set(components(graph(n, E, range(len(E)))).values())) == 1
    rank = short_rank(n, E, 2*m+2)
    assert rank == len(E)-2*n+1-(len(tails)-k+1)
    choices = [[-1]+[e for e, (u, v) in enumerate(tails) if i == u] for i in range(k)]
    count, covered = 0, set()
    for vector in product(*choices):
        if len({i if e == -1 else tails[e][1] for i, e in enumerate(vector)}) != k:
            continue
        used = set(vector)-{-1}
        covered.update(used)
        base = {e for e,(x,y,i,h,primary) in enumerate(E) if i in used and primary}
        moving = {E[e][0] for e in base}
        base.update(e for e,(x,y,i,h,_) in enumerate(E) if i == -1 and x not in moving)
        price = [(-1 if i in used else 1) if h == 0 else 0 for x,y,i,h,_ in E]
        EF = face(n, E, base, price)
        assert EF == {e for e,(x,y,i,h,_) in enumerate(E) if i in used or e in base}
        assert infer(n, E, EF) == truth
        count += 1
    print('width', m, 'vertices', 2*n, 'edges', len(E), 'rank mod 2', rank,
          'faces', count, 'unusable arcs', sorted(set(range(len(tails)))-covered))


def wiring():
    # At full load each of the five 6-cycles permits only identity and rotation.
    choices = [p for p in permutations(range(3)) if all((j-i) % 3 in (0,1) for i,j in enumerate(p))]
    maps = {tuple(range(3))}
    for _ in range(5):
        maps = {tuple(q[j] for j in p) for p, q in product(maps, choices)}
    assert len(maps) == 3 and (1,0,2) not in maps
    print('full-load bijections', sorted(maps))


if __name__ == '__main__':
    wiring()
    structural_test(2, [(0, 0)], 1)
    structural_test(2, [(0, 0), (0, 1), (0, 1), (1, 0), (1, 1)], 2)
    structural_test(3, [(0, 0), (0, 1), (1, 2), (2, 2)], 3)
    structural_test(3, [(0, 1), (1, 2), (2, 0), (2, 1)], 4)
