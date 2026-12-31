"""Small direct audits with a second path that executes the boundary transitions."""
from first_gap import first_gap, cover, Router
from itertools import product, combinations, permutations
from collections import Counter, defaultdict
from random import Random


def solutions(n, E):
    adj = [[] for i in range(n)]
    for i, (u,v,w) in enumerate(E):
        adj[u].append((v,i))
        adj[v].append((u,i))
    def rec(S):
        if not S:
            yield frozenset()
            return
        u = min(S)
        for v,i in adj[u]:
            if v in S:
                for H in rec(S-{u,v}):
                    yield H | {i}
    yield from rec(set(range(n)))


def double_cover(n, E):
    arc = defaultdict(list)
    for e, (u,v,c) in enumerate(E):
        arc[u,v].append(e)
        arc[v,u].append(e)
    groups = defaultdict(set)
    def rec(i, cols, cost, used):
        if i == n:
            groups[cost].update(used)
            return
        for v in cols:
            for e in arc.get((i,v), ()):
                rec(i+1, cols-{v}, cost+E[e][-1], used | {e})
    rec(0, set(range(n)), 0, set())
    if not groups:
        return None, None, set()
    a, *R = sorted(groups)
    return a, R[0]-a if R else None, groups[a]


def verify(n,E,S):
    ref = double_cover(n,E)
    custom = cover(n,E)
    assert ((custom[0],custom[1],custom[3]) if custom else (None,None,set())) == ref
    a,g,base = ref
    rows = list(solutions(n,E))
    S['graphs'] += 1
    if custom:
        S['fixed'] += min(custom[4],default=0)<0
    S['matchings'] += len(rows)
    for r in range(n//2 + 1):
        hits = [M for M in rows if sum(E[e][2] for e in M) == r]
        expected = len({M-base for M in hits})
        aa,gg,h,witness = first_gap(n,E,r)
        assert (aa,gg,h)==(a,g,expected), (n,E,r,ref,expected,h)
        assert ((witness is None and not hits) or
                (witness is not None and frozenset(witness) in hits and len(witness)==n//2))
        S['cases'] += 1
        S['multiple'] += len(hits)>expected
        if expected and r*2>a:
            S['outside'] += 1
            if custom and min(custom[4])<0:
                S['outside_fixed'] += 1


def boundary(S):
    # b is deliberately below the general bound in these tests. On these
    # particular patterns, compare with enumerating all vertex partitions.
    from verify_quotients import signed_partitions, layers, allcuts, succ
    rng = Random(40)
    cases = [
        ([(0,1,1),(1,0,1),(1,2,1),(2,0,1)], [0,1,2], [(1,),(2,),(3,),(2,1)]),
        ([(0,1,1),(2,3,1),(2,1,1),(0,3,1)], [0,1,0,1], [(1,1),(2,),(3,),(2,1)]),
        ([(0,2,1),(1,3,1),(0,4,1),(1,5,1),(2,5,1),(3,4,1)],
            [0,1,2,3,4,5], [(2,),(3,),(4,),(2,2),(3,1)]),
        ([(0,4,1),(1,5,1),(2,4,1),(3,5,1),(0,3,1)],
            [0,1,0,1,2,3],[(3,),(4,),(2,2),(2,1)])
    ]
    for pairs,tags,templates in cases:
        for lengths in templates:
            n = sum(lengths)
            for aux in (0,1):
                B = n-aux
                T = Router(pairs,tags,len(pairs)-aux,
                           lambda b,H: not (b==0 and H==frozenset({0,3})),B,1)
                full = T.small_template(succ(lengths))
                for cap in range(len(lengths), n):
                    # Brute sum over all images and partitions having a legal
                    # cap-sized cut, independent of the boundary implementation.
                    nxt = succ(lengths)
                    prev = [nxt.index(i) for i in range(n)]
                    legal = [(word,[c for c in allcuts(n,cap)
                                  if len(c)==cap and layers(word,nxt,c) is not None])
                             for word in signed_partitions(n)]
                    ref = 0
                    for A in product(range(len(pairs)*2),repeat=n):
                        if sum(e//2 == len(pairs)-1 for e in A) != aux and aux:
                            continue
                        if any(T.start[A[i]]!=T.stop[A[prev[i]]] for i in range(n)):
                            continue
                        for word,C in legal:
                            groups = defaultdict(list)
                            labels = {}
                            for i,e in enumerate(A):
                                b = word[i]//2
                                tag = T.start[e] ^ (word[i]&1)
                                if labels.setdefault(b,tag) != tag:
                                    break
                                groups[b].append((A[prev[i]]^1,e))
                            else:
                                if C:
                                    val = 1
                                    for H in groups.values():
                                        val *= T.cumulant(tuple(H))
                                    ref += val
                                    S["nonzero_terms"] += (val!=0)
                                    S["negative_terms"] += (val<0)
                    got = T.one_template(lengths,cap,2*n)
                    assert ref == got, (pairs,lengths,cap,aux,ref,got,full)
                    S["boundary_trials"] += 1
                    S["boundary_equals_full"] += ref==full
                    S["boundary_nonzero"] += bool(ref)


if __name__ == "__main__":
    S = Counter()
    rng=Random(777)
    for n in (0,1,2,3,4):
        pairs = list(combinations(range(n),2))
        for colors in product(range(3),repeat=len(pairs)):
            verify(n,[(u,v,c-1) for (u,v),c in zip(pairs,colors) if c],S)
    for n in (6,8):
        for _ in range(200):
            E = [(u,v,rng.randrange(2)) for u,v in combinations(range(n),2)
                 if rng.random() < (0.49 if n==6 else 0.33)]
            if E and rng.randrange(4)==0:
                i,j,c = rng.choice(E)
                E.append((j,i,rng.randrange(2)))
            verify(n,E,S)
    print("cover and PM",S,flush=True)
    boundary(S)
    print("boundary",S)
