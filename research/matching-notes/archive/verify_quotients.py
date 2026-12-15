"""Small exact tests for §7. This is an exponential reference checker, not the DP.

* Exhaust small abstract quotients and compare canonical cuts computed with
  and without boundary-state compression.
* Enumerate concrete closed walks, including ones reusing mates, and apply
  partition inversion. Compare counts with direct perfect matching enumeration.
"""
from collections import Counter
from itertools import combinations, product
from functools import lru_cache
from math import factorial, prod
from random import Random


def tuples(total, low=2):
    if not total:
        yield ()
    for s in range(low, total+1):
        for tail in tuples(total-s, low):
            yield (s,)+tail


def succ(lengths):
    out = []
    for s in lengths:
        i = len(out)
        out.extend(range(i+1, i+s))
        out.append(i)
    return tuple(out)


def signed_partitions(size, prefix=(), nblocks=0):
    if len(prefix) == size:
        yield prefix
        return
    for x in range(2*nblocks+1):
        yield from signed_partitions(size, prefix+(x,), nblocks+(x == 2*nblocks))


def allcuts(n, bound):
    return [frozenset(c) for s in range(bound+1) for c in combinations(range(n), s)]


def arcs(x, y):
    return {(x, y), (y ^ 1, x ^ 1)}


def layers(word, nxt, cut):
    """Peel source/sink pairs in full quotient. Independently check cursors."""
    present = set(range(len(word)))
    prev = {v: i for i, v in enumerate(nxt)}
    last = set()
    when = {}
    step = 0
    while present:
        active = {word[i] ^ j for i in present for j in (0, 1)}
        incoming = {b for i in present if i not in cut and nxt[i] in present
                    for _, b in arcs(word[i], word[nxt[i]])}
        sources = active-incoming
        if not sources:
            return None
        for x in active:
            # Actual neighbors in the uncut original path, viewed from x.
            before = ([prev[i] for i in present if word[i] == x and prev[i] not in cut] +
                      [nxt[i] for i in present if word[i] == x ^ 1 and i not in cut])
            ok = present.isdisjoint(before)
            assert (x in sources) == ok
            if step and ok:
                assert not last.isdisjoint(before)
        last = {i for i in present if word[i] in sources or word[i] ^ 1 in sources}
        for i in last:
            when[i] = step
        present -= last
        step += 1
    return when


def closure(rel):
    ans = set(rel)
    for v in {x for edge in ans for x in edge}:
        ins = [a for a, b in ans if b == v]
        outs = [b for a, b in ans if a == v]
        ans.update(product(ins, outs))
    if any(x == y for x, y in ans):
        return None
    return frozenset(ans)


def canonical(word, nxt, cut, when, bound):
    """Alternative cuts tracked only by size, first differing bin and closure."""
    n = len(word)
    order = sorted(range(n), key=lambda i: (max(when[i], when[nxt[i]]), i))
    bins = [2*sum(x < i for x in cut)+(i in cut) for i in range(n)]
    same = 2*n+2
    states = {(0, same, frozenset())}
    for pos, i in enumerate(order):
        future = {word[a] ^ j for b in order[pos+1:] for a in (b, nxt[b]) for j in (0, 1)}
        new = set()
        for ndel, first, rel in states:
            for delete in (False, True):
                if ndel+delete > bound:
                    continue
                rc = rel if delete else closure(rel | arcs(word[i], word[nxt[i]]))
                if rc is not None:
                    delta = first if delete == (i in cut) else min(first, bins[i])
                    keep = frozenset((a,b) for a,b in rc if a in future and b in future)
                    new.add((ndel+delete, delta, keep))
        states = new
    return not any(delta != same and delta % 2 == 0 for _, delta, _ in states)


def verify_shapes():
    c = Counter()
    for n in range(2, 6):
        for lengths in tuples(n):
            nxt = succ(lengths)
            for word in signed_partitions(n):
                c['shapes'] += 1
                # Adjacent occurrences of the same pair cannot map into a simple graph.
                if any(word[i]//2 == word[j]//2 for i,j in enumerate(nxt)):
                    continue
                bound = min(3, n)
                feasible = []
                kept = []
                for cut in allcuts(n, bound):
                    when = layers(word, nxt, cut)
                    if when is not None:
                        c['feasible_cuts'] += 1
                        feasible.append(cut)
                        if canonical(word, nxt, cut, when, bound):
                            kept.append(cut)
                if feasible:
                    best = max(feasible, key=lambda f: tuple(i in f for i in range(n)))
                    assert kept == [best], (word, nxt, kept, best)
                    c['tested'] += 1
    print("abstract quotient checks", c, flush=True)


def perfect_matchings(V, edges):
    if not V:
        yield ()
        return
    a, *rest = V
    for b in rest:
        if (a, b) in edges:
            for partial in perfect_matchings([x for x in rest if x != b], edges):
                yield ((a,b),)+partial


def walks(arcs_by_source, length):
    def grow(prefix, cost, distance):
        for v, c, d in arcs_by_source[prefix[-1]]:
            if len(prefix) < length:
                yield from grow(prefix+(v,), cost+c, distance+d)
            elif v == prefix[0]:
                yield prefix, cost+c, distance+d
    for v in arcs_by_source:
        yield from grow((v,), 0, 0)


@lru_cache(None)
def mobius_sum(size):
    # Recurrence chooses the first position's entire block including itself.
    if not size:
        return 1
    return sum((-1)**(s-1)*factorial(s-1)*mobius_sum(size-s)
               for s in range(1, size+1) for _ in combinations(range(size-1), s-1))


def verify_graph(n, edges, stats):
    N = n//2
    A = [(2*i,2*i+1) for i in range(N)]
    adj = {i: [] for i in range(n)}
    red = sum(edges[e][0] for e in A)
    direct = Counter()
    for M in perfect_matchings(list(range(n)), edges):
        direct[sum(edges[e][0] for e in M),sum(edges[e][1] for e in M)] += 1
    stats["matchings"] += direct.total() if hasattr(direct, "total") else sum(direct.values())
    for (u, v), (color, length) in edges.items():
        if (u,v) not in A:
            c = 2*color-edges[A[u//2]][0]-edges[A[v//2]][0]
            adj[u].append((v ^ 1, c, length))
            adj[v].append((u ^ 1, c, length))
    circles = {j: list(walks(adj, j)) for j in range(2, N+1)}
    derived = Counter({(red, 0): 1})
    for p in range(2, N+1):
        for lengths in tuples(p):
            count = Counter()
            for choices in product(*(circles[s] for s in lengths)):
                stats['tuples'] += 1
                ids = Counter(x//2 for w,_,_ in choices for x in w)
                coeff = prod(mobius_sum(u) for u in ids.values())
                if not coeff:
                    stats['cancelled'] += 1
                    continue
                score = sum(c for _,c,_ in choices)
                assert score % 2 == 0
                count[red+score//2, sum(d for _,_,d in choices)] += coeff
            mult = prod(lengths) * 2**len(lengths) * prod(factorial(v) for v in Counter(lengths).values())
            # Only use nondecreasing length lists, divide repetitions by multiplicity.
            if tuple(sorted(lengths)) == lengths:
                for key, val in count.items():
                    assert val % mult == 0
                    derived[key] += val//mult
    assert derived == direct, (edges, derived, direct)
    stats['graphs'] += 1


def main():
    verify_shapes()
    stats = Counter()
    for coding in product((None,0,1),repeat=4):
        edges = {(0,1):(0,0), (2,3):(1,0)}
        for e, c in zip([(0,2),(0,3),(1,2),(1,3)], coding):
            if c is not None:
                edges[e] = c, 1
        verify_graph(4,edges,stats)
    rng = Random(1226)
    for n in (6, 8, 10, 12):
        for i in range(20):
            edges = {(2*j,2*j+1):(rng.randrange(2),0) for j in range(n//2)}
            for x,y in combinations(range(n),2):
                if (x,y) not in edges and rng.random() < 3.0/n:
                    edges[x,y] = rng.randrange(2), rng.randrange(4)
            verify_graph(n,edges,stats)
    print("walk checks", stats)


if __name__ == "__main__":
    main()
