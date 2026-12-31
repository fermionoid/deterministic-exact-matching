"""Third independent review. Use raw bipartite PM spectra, without network assumptions."""
from random import Random
from port_network import identifications
from port_discounts import prices
from check_port_discounts import obstruction


def raw_spectrum(n, edges):
    # Row-by-row assignment on the ORIGINAL graph. Prune when a column has
    # expired without ever being covered. There is no reference to layers.
    rows = [[] for _ in range(n)]
    last = [-1]*n
    for i, j, w in edges:
        rows[i].append((1 << j, w))
        last[j] = max(last[j], i)
    if -1 in last:
        return set()
    expiry = [0]*n
    for j, i in enumerate(last):
        expiry[i] |= 1 << j
    live = {0: {0}}
    for row, close in zip(rows, expiry):
        nxt = {}
        for used, costs in live.items():
            for bit, w in row:
                if used & bit or close & ~(used | bit):
                    continue
                nxt.setdefault(used | bit, set()).update(c+w for c in costs)
        live = nxt
    return live.get((1 << n)-1, set())


def certify(n, edges, table):
    for value, pm in table.items():
        assert len(pm) == n and all(type(e) is int and 0 <= e < len(edges) for e in pm)
        assert {edges[e][0] for e in pm} == set(range(n))
        assert {edges[e][1] for e in pm} == set(range(n))
        assert sum(edges[e][2] for e in pm) == value


def expand(m, arms, length, diagonal, forwards, sparse_last=False):
    # Each arm has length forward steps. Row labels of the initial layer come first.
    n = m*(1+arms*(length-1))
    edges = [(i, i, diagonal(i)) for i in range(n)]
    for a in range(arms):
        path = [0]+[1+a*(length-1)+j for j in range(length-1)]+[0]
        for k,(u,v) in enumerate(zip(path, path[1:])):
            for i in range(m):
                for j in range(m):
                    if sparse_last and k == length-1 and (j-i) % m > 1:
                        continue
                    edges.extend((m*u+i, m*v+j, w) for w in forwards(a,k,i,j,m*u+i))
    return n, edges


def side_examples():
    for kind in ('side', 'origin'):
        def d(i):
            return int(kind == 'side' and i == 2)
        def costs(a,k,i,j,row):
            return [int(d(row) or (k == 2 and i == j == 0)
                        or (kind == 'origin' and k == 1 and i == j == 0))]
        n, E = expand(2, 1, 4, d, costs)
        truth = raw_spectrum(n, E)
        cases = [E, [(j,i,w) for i,j,w in E]] if kind == 'side' else [
            E, [((i+4)%n,(j+4)%n,w) for i,j,w in E],
            [((j+4)%n,(i+4)%n,w) for i,j,w in E]]
        for ix, G in enumerate(cases):
            assert truth == raw_spectrum(n, G)
            desc, = identifications(n, G)
            assert desc.projection() is None
            answer = prices(desc)
            if ix == 0:
                assert set(answer) == truth
                certify(n, G, answer)
            else:
                assert answer is None
            print(kind, ix, 'truth', sorted(truth), 'returned',
                  None if answer is None else sorted(answer))
        # Test ID validation in isolation. Python indexes the same edges from the end.
        neg = tuple(e-len(G) for e in desc.diagonal)
        desc.check(neg, sum(G[e][2] for e in neg))
        print('check accepted negative IDs', neg)


def weakened():
    examples = [
        ('same-side conflict', 2, 2, 4, lambda i:0,
         lambda a,k,i,j,r:[int(k == i == j == 0)], False, 2),
        ('both ends on one chain', 2, 1, 5, lambda i:0,
         lambda a,k,i,j,r:[int(0 < k < 4 or (k == 0 and i == j == 0)
                                  or (k == 4 and i == j == 1))], False, 5),
        ('one free step too few', 3, 1, 6, lambda i:0,
         lambda a,k,i,j,r:[int(0 < k < 4 or (k == 0 and i == j == 0)
                                  or (k == 4 and i == 0 and j == 1))], True, 5),
        ('no neutral perfect matching', 2, 1, 4, lambda r:int(r == 2),
         lambda a,k,i,j,r:[1 if k != 1 else int(i == j-1 or (j==0 and i==1))], False, 7),
        ('two deviations per step', 2, 1, 4, lambda i:0,
         lambda a,k,i,j,r:[int(k != 1 or i != j)], False, 7),
    ]
    for label, m, a, length, diag, f, sparse, fake in examples:
        n, E = expand(m, a, length, diag, f, sparse)
        true = raw_spectrum(n, E)
        assert fake not in true
        desc = next(identifications(n, E))
        assert prices(desc) is None
        print(label, 'true', sorted(true), 'spurious if weakened', fake)


def transformed_obstruction():
    n, E, base = obstruction()
    truth = {base+2*(x+15*y+32*z)-d for x in range(7) for y in range(7-x)
             for z in range(7-x-y) for d in range(1+int(z>0))}
    for swap, G in enumerate((E, [(j,i,w) for i,j,w in E])):
        desc = next(identifications(n, G))
        assert desc.width == 6 and len(desc.links) == 3
        answer = prices(desc)
        if not swap:
            certify(n, G, answer)
            assert set(answer) == truth and n//2 not in truth
        else:
            assert answer is None
        print('4620 vertices, transposed', bool(swap), 'returned',
              None if answer is None else len(answer))


def randomized():
    rng = Random(303031)
    counts = [0, 0, 0, 0]
    for trial in range(100):
        m = 2 + (trial % 3)
        arms = 1+(trial%4 != 0)+(trial%5 == 0)
        length = 2*m+1
        n = m*(1+arms*(length-1))
        kind = trial%5
        red = kind < 2
        diag = [rng.randrange(2) if red else rng.randrange(-15, 16) for _ in range(n)]
        if kind == 3:
            diag = [x+(1<<500) for x in diag]
        changes = {}
        for a in range(arms):
            for k in range(length):
                event = m-1 <= k <= length-m
                if arms > 1 and a == 0 and kind in [0,2]:
                    event |= k < m-1
                if arms > 1 and a == 0 and kind in [1,3]:
                    event |= k > length-m
                changes[a,k] = (event, rng.randrange(m), rng.randrange(2), 0 if red else rng.randrange(-3,4))
        def costs(a,k,i,j,r):
            event, idx, by_row, slope = changes[a,k]
            w = diag[r]+slope
            out = [w]
            if event and (i if by_row else j) == idx and rng.randrange(3):
                out.append(1-w if red else w+rng.choice((-1,1)))
                if not red and rng.randrange(3) == 0:
                    out.extend([w-1, w+1])
            return out
        n,E = expand(m, arms, length, lambda i:diag[i], costs)
        truth = raw_spectrum(n,E)
        # Keep origin 0 in a pure cycle. The separate root tests vary this.
        rows, cols = list(range(n)), list(range(n))
        rng.shuffle(rows)
        rng.shuffle(cols)
        if arms == 1:
            pos = rows.index(0)
            rows[0],rows[pos] = rows[pos],rows[0]
        F = [(rows[i],cols[j],w) for i,j,w in E]
        rng.shuffle(F)
        desc = next(identifications(n,F))
        table = prices(desc)
        assert table is not None and set(table)==truth
        certify(n,F,table)
        counts[0] += 1
        counts[1] += len(table)
        counts[2] += red
        counts[3] += desc.projection() is None
    print('raw comparison: cases, spectra entries, red/blue, nonaffine', counts)


if __name__ == '__main__':
    side_examples()
    weakened()
    randomized()
    transformed_obstruction()
