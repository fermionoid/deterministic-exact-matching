"""Independent checks of the pinned bipartite residue table; CPython and NetworkX."""
import sys
from collections import Counter
from itertools import product
from random import Random
from traceback import extract_tb
import networkx
import bip_prime as target


def enumerate_pm(n, edges):
    rows = [[] for _ in range(n)]
    for i,(a,b,_) in enumerate(edges):
        rows[a].append((i,1 << b))
    def visit(u, seen, ids):
        if u == n:
            yield ids
            return
        for e,j in rows[u]:
            if not (seen & j):
                yield from visit(u+1, seen|j, ids+(e,))
    return list(visit(0,0,()))


def verify_table(n, edges, q, table, costs):
    assert table is not None and set(table) == costs, (edges, q, table, costs)
    for cost,ids in table.items():
        assert len(ids) == n and all(0 <= e < len(edges) for e in ids)
        assert {edges[e][0] for e in ids} == set(range(n))
        assert {edges[e][1] for e in ids} == set(range(n))
        assert sum(edges[i][2] for i in ids) % q == cost


def trial(n, edges, q, stats, inner=False):
    def weight(x):
        return sum(edges[i][2] for i in x) % q
    matchings = enumerate_pm(n, edges)
    costs = {weight(x) for x in matchings}
    stats['graphs'] += 1
    stats['matchings'] += len(matchings)
    for b in sorted({0,1,min(2,n),n}):
        output = target.residues(n, edges, q, b)
        if output is None:
            stats['inconclusive'] += 1
            if len(costs) == q:
                stats['full_inconclusive'] += 1
            assert matchings and b < n and q > 2
        else:
            verify_table(n,edges,q,output,costs)
            stats['tables'] += 1
    if not matchings or not inner:
        return
    # Bypass the baseline choice and early packing: exercise every pin set
    # against the actual matching definition under a specified reference.
    base = matchings[0]
    offset = weight(base)
    right = {edges[e][1]:u for u,e in enumerate(base)}
    arcs = [(i,right[j],(z-edges[base[i]][2])%q) for i,j,z in edges]
    for mask in range(1 << n):
        pins = {i for i in range(n) if mask >> i & 1}
        ok = not any(weight(x) != offset and all(x[u]==base[u] for u in pins)
                     for x in matchings)
        cycle,parts = target._inspect(arcs,set(range(n))-pins,q)
        assert (cycle is None) == ok
        if cycle is not None:
            assert len(set(arcs[i][0] for i in cycle)) == len(cycle)
            assert not pins.intersection(arcs[i][0] for i in cycle)
            assert all(arcs[e][0] == arcs[cycle[j-1]][1] for j,e in enumerate(cycle))
            assert sum(arcs[e][2] for e in cycle) % q
            stats['checked_cycles'] += 1
        else:
            ans = target._table(arcs,pins,parts,q)
            out = {(c+offset)%q:es for c,es in ans.items()}
            verify_table(n,edges,q,out,costs)
            stats['pinned_tables'] += 1


def finite():
    totals = Counter()
    for presence in product(range(8),repeat=4):
        e = [(p//2,p%2,c) for p,x in enumerate(presence)
             for c in range(3) if (x >> c) & 1]
        trial(2,e,3,totals,True)
    print('all 2+2 mod 3',dict(totals),flush=True)
    rng = Random(291)
    totals = Counter()
    for q in (1,2,3,4,5,6,7,11):
        trial(0,[],q,totals,True)
        trial(1,[(0,0,w) for w in range(3)],q,totals,True)
        for n in range(1,8):
            for rep in range(14):
                e = [(u,u,rng.randrange(-90,91)) for u in range(n)] if rep else []
                for t in range(rng.randrange(1,3*n+2)):
                    w = rng.randrange(-200,201)
                    if t % 4 == 0:
                        w *= 1 << (501+n)
                    e.append((rng.randrange(n),rng.randrange(n),w))
                rng.shuffle(e)
                trial(n,e,q,totals,rep in (1,2,3) and n <= 6)
    # DAG of many components after removing position 0. Two simultaneous
    # chains through a cut if both 0 and 1 are pinned.
    for q in (2,3,5,8):
        e = [(i,i,0) for i in range(7)]
        e += [(i,(i+1)%7,1+i) for i in range(7)]
        e += [(i,j,(3*i+2*j)%q) for i in range(7) for j in range(7)
              if i+2 <= j or (i>4 and j<2)]
        trial(7,e,q,totals,True)
    print('additional',dict(totals),flush=True)
    a = [(0,0,x) for x in range(3)]
    print('one pair',target.residues(1,a,3,0),target.residues(1,a,3,1))


def stack_cases():
    print('CPython',sys.version.split()[0],'NetworkX',networkx.__version__,
          'recursion limit',sys.getrecursionlimit(),flush=True)
    for n,budget,style in [(4,0,'chain'), (1000,0,'chain'),
                           (5,4,'star'), (510,509,'star'), (1010,1008,'star')]:
        if style == 'chain':
            q = 2
            e = [(i,j,0) for i in range(n-1) for j in (i,i+1)] + [(n-1,0,0)]
        else:
            q = 3
            e = [(i,i,0) for i in range(n)]
            for i in range(n-1):
                e.extend([(i,n-1,1),(n-1,i,0)])
        try:
            table = target.residues(n,e,q,budget)
            verify_table(n,e,q,table,{0} if style=='chain' else {0,1})
            print(style,n,budget,'ok',list(table))
        except RecursionError as exc:
            frames = extract_tb(exc.__traceback__)
            print(style,n,budget,'RecursionError',str(exc),
                  Counter(f.name for f in frames if f.name in ('visit','branch','depth_first_search')),
                  'last',frames[-1].name,frames[-1].lineno,flush=True)


if __name__ == "__main__":
    if 'stack' not in sys.argv:
        finite()
    if 'finite' not in sys.argv:
        stack_cases()
