"""Test Section 44.5 using brute-force matching as a leaf oracle.

Finite small source cuts. At each leaf check BOTH directions of rebuilding
the original slots on the specific edge occurrences of each matching.
"""
from itertools import product, permutations, combinations
from collections import Counter
from random import Random


def verify(n,E,orig,allowed,stats):
    V = frozenset(range(2*n))
    X = frozenset(range(n))
    def deg(S):
        return 2*len(X&S)-len(S)

    def crosses(e,S):
        x,y = E[e]
        return x in S and y not in S

    allmatch = []
    lookup = {e:i for i,e in enumerate(E)}
    for p in permutations(range(n,2*n)):
        if all(e in lookup for e in enumerate(p)):
            allmatch.append(frozenset(lookup[e] for e in enumerate(p)))
    wanted = set()
    for M in allmatch:
        ok = True
        for s,S in enumerate(orig):
            here = [e for e in M if crosses(e,S)]
            assert len(here)==deg(S)
            ok &= any(all(e in allowed[s][i] for i,e in enumerate(p))
                      for p in permutations(here))
        if ok:
            wanted.add(M)

    def partition(edges):
        todo = set(V)
        while todo:
            C = {min(todo)}
            while True:
                F = C|{x for e in edges if C.intersection(E[e]) for x in E[e]}
                if F==C:
                    break
                C = F
            todo -= C
            yield frozenset(C)

    actual = set()
    def solve(fam,match,clean):
        if not match:
            return
        edges = set().union(*match)
        if clean:
            fam = [S&C for C in partition(edges) for S in fam if deg(S&C)]
        origin = {}
        for e in edges:
            x,y = E[e]
            assert all(x in S or y not in S for S in fam)
            I = [i for i,S in enumerate(fam) if crosses(e,S)]
            J = [i for i,S in enumerate(orig) if crosses(e,S)]
            assert len(I)==len(J)
            origin[e] = dict(zip(I,J))
        assert all(deg(S) in (1,2) for S in fam)
        components = list(partition(edges))
        for i,j in combinations(range(len(fam)),2):
            S,T = fam[i],fam[j]
            A,U = S&T,S|T
            if not (A and S-T and T-S):
                continue
            W = next(C for C in components if A<=C)
            if not W-U:
                continue
            if deg(A)<=2 and deg(U)<=2:
                stats['union'] += 1
                solve([s for a,s in enumerate(fam) if a not in (i,j)]+[A,U],
                      match,False)
            else:
                flip = deg(U)==1
                stats['sink' if flip else 'source'] += 1
                for k in (i,j):
                    B = W-U if flip else A
                    D = (W-fam[k] if flip else fam[k])-B
                    forbidden = {e for e in edges if
                                 (E[e][flip] in B and E[e][not flip] in D)}
                    new = [W-B,W-D] if flip else [B,D]
                    solve(fam[:k]+fam[k+1:]+new,
                          [M for M in match if not M&forbidden],True)
            return
        stats['leaves'] += 1
        # All bijections that can be used by this M are precisely those
        # obtained by assigning each occurrence to an eligible original slot.
        for M in match:
            current = [(i,e) for i,S in enumerate(fam) for e in sorted(M)
                       if crosses(e,S)]
            assert len(current)==sum(map(deg,orig))
            options = [[(j,t) for t,L in enumerate(allowed[j]) if e in L]
                       for i,e in current for j in (origin[e][i],)]
            if any(len(set(q))==len(q) for q in product(*options)):
                actual.add(M)
            stats['leaf matchings'] += 1
    solve(list(orig),allmatch,True)
    stats['instances'] += 1
    assert wanted==actual


def main():
    rng = Random(44045)
    stats = Counter()
    for n in range(3,8):
        V = range(2*n)
        for _ in range(180):
            E = [(i,n+j) for i in range(n) for j in range(n)
                 if i==j or rng.random()<.35]
            cand = []
            # Retain sides whose non-source edges are absent on construction.
            for m in range(1,1<<(2*n)):
                if 2*bin(m&((1<<n)-1)).count('1')-bin(m).count('1') not in (1,2):
                    continue
                if all((m>>x)&1 or not (m>>y)&1 for x,y in E):
                    cand.append(frozenset(v for v in V if (m>>v)&1))
            if not cand:
                continue
            for _ in range(4):
                orig = rng.choices(cand,k=4)
                allowed = [[set(e for e in range(len(E)) if rng.random()<.7)
                            for i in range(2*sum(x<n for x in S)-len(S))]
                           for S in orig]
                verify(n,E,orig,allowed,stats)
    print(stats)


if __name__=='__main__':
    main()
