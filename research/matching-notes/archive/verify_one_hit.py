"""Independent exhaustive and seeded checks of one_hit.py."""
from collections import Counter
from itertools import combinations, product
from random import Random

from one_hit import coefficient, pfaffian, primes, probe, solve


def direct_pf(a):
    if not a:
        return 1
    total = 0
    for i in range(1, len(a)):
        tail = [j for j in range(1,len(a)) if i != j]
        total += (-1)**(i+1)*a[0][i]*direct_pf([[a[u][v] for v in tail] for u in tail])
    return total


def brute(edges, vertices):
    if not vertices:
        yield ()
        return
    root = min(vertices)
    for i, (x, y, _) in enumerate(edges):
        if root in (x,y) and {x,y} <= vertices:
            for M in brute(edges, vertices-{x,y}):
                yield (i,)+M


def check(n, edges, h, rng, stats):
    actual = list(brute(edges,set(range(n))))
    stats["graphs"] += 1
    for r in range(n//2+1):
        candidates = [M for M in actual if sum(edges[e][2] for e in M) == r]
        stats["tasks"] += 1
        answer = solve(n, edges, r, D=1, B=1, h=h, max_probes=3)
        stats[answer.status] += 1
        if answer.status == "YES":
            assert answer.witness in candidates
        elif answer.status == "NO":
            assert not candidates
        # A separate probe for a possibly cancelling integer assignment.
        scores = [rng.randrange(3) for _ in edges]
        signed = Counter()
        for M in candidates:
            v = sum((sorted(edges[e][:2]) for e in M), [])
            inv = sum(u>w for i,u in enumerate(v) for w in v[i+1:])
            signed[sum(scores[e] for e in M)] += (-1)**inv
        witness = probe(n,edges,r,scores)
        assert (witness is not None) == any(signed.values())
        if witness is not None:
            assert witness in candidates
        if candidates and not any(signed.values()):
            stats["cancelled"] += 1


def main():
    rng, stats = Random(20261213), Counter()
    for size in (0,2,4,6,8,10):
        for _ in range(70):
            a = [[0]*size for _ in range(size)]
            for i,j in combinations(range(size),2):
                a[i][j] = rng.randrange(-3,4)
                a[j][i] = -a[i][j]
            assert pfaffian(a) == direct_pf(a)
    for _ in range(500):
        digits = [rng.randrange(-63,64) for _ in range(16)]
        v = sum(x<<(8*i) for i,x in enumerate(digits))
        assert [coefficient(v,i,8) for i in range(len(digits))] == digits
    for codes in product((None,0,1), repeat=6):
        edges = [(u,v,x) for (u,v),x in zip(combinations(range(4),2),codes) if x is not None]
        check(4,edges,[0]*len(edges),rng,stats)
    for n in (6,8,10):
        for _ in range(16):
            edges = [(x,y,rng.randrange(2)) for x,y in combinations(range(n),2) if rng.randrange(3)==0]
            if edges:
                edges.append(edges[0])
            check(n,edges,[rng.randrange(2) for _ in edges],rng,stats)
    # Affine lifting has two equally good choices per 4-cycle component.
    # Number the four edges so both perfect matchings have opposite Pf signs.
    edges = []
    for v in range(0,16,4):
        edges.extend([(v,v+2,0),(v+1,v+3,1),(v,v+3,1),(v+1,v+2,0)])
    assert probe(16, edges, 4, [0]*len(edges)) is None
    ans = solve(16,edges,4,D=4,B=1)
    assert ans.status == "YES" and ans.witness in list(brute(edges,set(range(16))))
    four = [(0,1,0),(2,3,0),(0,3,1),(1,2,1)]
    assert solve(4,four,1,D=1).status == "undecided"
    assert solve(4,four,1,D=6).status == "NO"
    forced = [(0,1,0),(2,4,0),(3,5,1),(2,5,1),(3,4,0)]
    assert solve(6,forced,1,D=1,B=2,max_probes=2).status == "undecided"
    two = solve(6,forced,1,D=1,B=2)
    assert two.status == "YES" and two.reason == "p=2, q=5"
    assert two.witness in list(brute(forced,set(range(6))))
    assert solve(0,[],0).status == "YES"
    assert solve(1,[],0).status == "NO"
    assert probe(4,four,-1,[0]*4) is None
    print("420 skew matrices, 500 signed digit lists, graph checks", stats)
    print("4 independent switches", ans)
    print("tie after first stage", two)
    print("primes", list(primes(10)))


if __name__ == "__main__":
    main()
