"""Replay checks for pair propagation. All enumerations here are test oracles."""
from collections import Counter
from random import Random
from itertools import combinations
from conflicts import longer_moves, propagate, strengthen
from leading import _prices, _prune, _compress, solve
from test_leading import all_pm, odd_sign, ring


def obstruction(n, edges):
    """Return a parity obstruction to an affine sign on all perfect matchings."""
    pms = all_pm(n, edges)
    pivots = {}
    for j, pm in enumerate(pms):
        row = (1 << len(edges)) | sum(1 << i for i in pm)
        bit = odd_sign(pm, edges)
        mark = 1 << j
        while row:
            k = row.bit_length() - 1
            if k not in pivots:
                pivots[k] = row, bit, mark
                break
            x, y, z = pivots[k]
            row, bit, mark = row ^ x, bit ^ y, mark ^ z
        if not row and bit:
            return [pms[i] for i in range(j+1) if mark >> i & 1]
    return []


def block(h):
    assert h >= 7
    return [(i, h+(i+s)%h, 0) for i in range(h) for s in [0, 1, 3]]


def prices(h, seed):
    if seed == 0:
        return [int(i%3 != 0) for i in range(3*h)]
    if seed == 1:
        return _prices(2*h, block(h), None)
    rng = Random(seed)
    return [rng.randrange(4) for _ in range(3*h)]


def local(h, seed, width):
    """Ignore both port equations, all colour equations and all external edges."""
    n = 2*h
    edges = block(h)
    cost = prices(h, seed)
    _, es, p, inc, _, bans, _, _ = _prune(n, edges, cost, 0)
    assert es == edges
    interior = inc[1:-1]
    clauses = longer_moves(edges, p, inc, width)
    out = propagate(interior, bans, clauses)
    a, pairs = _compress(edges, interior, [], bans, 0)
    return dict(out, width=width, seed=seed, clauses=len(clauses),
                rank=2*len(pairs), affine=a)


def trace(h, count):
    obs = obstruction(2*h, block(h))
    if not obs:
        return dict(obstruction=False)
    best = dict(rank=100000)
    runs = 0
    for width in range(6, 2*h+1, 2):
        for seed in range(count):
            r = local(h, seed, width)
            runs += 1
            if r['rank'] < best['rank']:
                best = r
                if not best['rank']:
                    return dict(best=best, runs=runs, obstruction=len(obs))
    return dict(best=best, runs=runs, obstruction=len(obs))


def necklace(t, h, seed):
    edges, cost = [], []
    for i in range(t):
        a = 2*h*i
        for u, v, _ in block(h):
            edges.append((a+u, a+v, int(i < t//2)))
        edges.append((a+2*h-1, (a+2*h)%(2*h*t), 0))
        cost += prices(h, seed) + [0]
    return edges, cost


def subdivide(t, length):
    assert length >= 3 and length%2
    es = ring(t)
    n = 6*t
    edges, cost = [], []
    for e, (a, b, w) in enumerate(es):
        a, b = min(a, b), max(a, b)
        verts = [a] + list(range(n, n+length-1)) + [b]
        n += length-1
        for k, (x, y) in enumerate(zip(verts, verts[1:])):
            edges.append((min(x, y), max(x, y), w if not k else 0))
            # Monge prices on each 3 by 3 block. Links cost zero.
            cost.append((a%6)*((b%6)-3) if k == 0 and a//6 == b//6 else 0)
    return n, edges, cost


def ranks(n, edges, price, target, width):
    edges = [(min(u, v), max(u, v), w) for u, v, w in edges]
    _, es, p, inc, red, bans, _, _ = _prune(n, edges, price, target)
    a = _compress(es, inc, red, bans, target)
    out = strengthen(es, p, inc, bans, width)
    b = _compress(es, inc, red, bans, target)
    return dict(out, n=n, before=2*len(a[1]), after=2*len(b[1]))


def random_checks(seed, count):
    rng = Random(seed)
    stats = Counter()
    for rep in range(count):
        n = (6, 8, 10)[rep%3]
        raw = [(a, b, rng.randrange(2)) for a, b in combinations(range(n), 2)
               if rng.random() < .5]
        if raw and rep%2:
            a, b, w = rng.choice(raw)
            raw.extend([(a,b,w),(a,b,1-w)])
        cost = _prices(n, raw, None if rep%3 == 0 else [rng.randrange(4) for _ in raw])
        orig = all_pm(n, raw)
        stats['graphs'] += 1
        for r in range(n//2 + 1):
            sol = {tuple(sorted(pm)):sum(cost[e] for e in pm) for pm in orig
                   if sum(raw[e][2] for e in pm) == r}
            ids, es, p, inc, red, bans, _, _ = _prune(n, raw, cost, r)
            old = _compress(es, inc, red, bans, r)
            counts = strengthen(es, p, inc, bans, 6)
            new = _compress(es, inc, red, bans, r)
            stats['targets'] += 1
            stats['clauses'] += counts['clauses']
            stats['learned'] += counts['learned']
            stats['to_zero'] += int(bool(old[1]) and not new[1])
            for pm, value in sol.items():
                if value != min(sol.values()):
                    continue
                stats['minima'] += 1
                small = [ids.index(i) for i in pm]
                for a, b in combinations(small, 2):
                    assert b not in bans[a]
                mask = sum(1 << i for i in small)
                def parity(a):
                    return (a & mask).bit_count() % 2
                q = ((new[0] >> len(es)) ^ parity(new[0]))
                q ^= sum(parity(a)*parity(b) for a, b in new[1]) % 2
                assert q == odd_sign(pm, raw)
            ans = solve(n, raw, r, price=cost, cycle_width=6, rank_cap=4)
            stats[ans['answer']] += 1
            if ans['answer'] == 'yes':
                assert tuple(ans['matching']) in sol
            elif ans['answer'] == 'no':
                assert not sol
            else:
                assert ans['rank'] > 4
    return dict(stats)


def run(kind, seed, count):
    if kind == 'random':
        return random_checks(seed, count)
    if kind == 'trace':
        return trace(seed, count)
    if kind == 'path':
        n, es, cost = subdivide(seed, count)
        return ranks(n, es, cost, 3*seed//2, 4)
    if kind == 'block':
        h = seed
        result = trace(h, count)
        if 'best' not in result or result['best']['rank']:
            return result
        best = result['best']
        t = 4
        es, cost = necklace(t, h, best['seed'])
        n = 2*t*h
        result['ring'] = ranks(n, es, cost, 2*h, best['width'])
        result['checks'] = []
        for r in [2*h-2, 2*h-1, 2*h]:
            out = solve(n, es, r, price=cost, rank_cap=0, cycle_width=best['width'])
            assert out['rank'] == 0
            assert out['answer'] == ('no' if r == 2*h-1 else 'yes')
            result['checks'].append((r, out['answer']))
        return result
    raise ValueError(kind)


if __name__ == '__main__':
    import json, sys
    print(json.dumps(run(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]))))
