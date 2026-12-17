"""Independent exact comparisons for the two-choice decomposition."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from random import Random
from red_chain import chain,slabs,spectrum
from unweighted import maximum


def ladder(m):
    n = 6*m+6
    E,N = [],[]
    for a in [0,n-3]:
        N.append(len(E))
        E.extend((a+i,a+(i+1)%3,0) for i in range(3))
    right = (0,1,2)
    for a in range(3,n-3,6):
        N.extend(len(E)+i for i in range(3))
        links = [(0,1),(2,3),(4,5),(1,2),(0,4),(3,4),(1,5),(1,4),(1,3)]
        E.extend((a+u,a+v,int(i==0)) for i,(u,v) in enumerate(links))
        E.extend((u,a+i,0) for i,u in enumerate(right))
        right = (a+2,a+5,a+4)
    E.extend((u,n-3+i,0) for i,u in enumerate(right))
    return n,E,N


def bicritical(n,E):
    return all(2*len(maximum(n,[(u,v) for u,v,c in E if a not in (u,v)
                                 and b not in (u,v)]))==n-2
               for a,b in combinations(range(n),2))


def reference(n,E):
    adj = [[] for _ in range(n)]
    for i,(u,v,c) in enumerate(E):
        if u!=v:
            adj[min(u,v)].append((max(u,v),i,c))
    @lru_cache(None)
    def rec(U):
        if not U:
            return {0:()}
        x = min(U)
        out = {}
        for v,i,c in adj[x]:
            if v in U:
                for a,I in rec(U-{x,v}).items():
                    out.setdefault(a+c,I+(i,))
        return out
    return rec


def check(n,E,N,stats,large=False):
    V = frozenset(range(n))
    k,cuts = chain(n,E,N)
    stats['cases'] += 1
    stats['cuts'] += len(cuts)
    stats['nonempty chains'] += int(bool(cuts))
    pieces = [U for arcs in slabs(n,cuts) for S,T,U in arcs]
    assert sum(map(len,pieces))<=4*n
    assert max(map(len,pieces))<=n-2*len(cuts)
    for A,B,P in cuts:
        for S in (A,B):
            assert sum((E[i][0] in S)!=(E[i][1] in S) for i in N)==1
        assert not any((u in A and v in B) or (v in A and u in B) for u,v,c in E)
        assert all((u not in A|B or v in A|B or v in P) and
                   (v not in A|B or u in A|B or u in P) for u,v,c in E)
    out = spectrum(n,cuts,reference(n,E))
    for S in pieces:
        assert len(S)-2*sum(E[i][0] in S and E[i][1] in S for i in N) in (0,2)
    for c,I in out.items():
        assert sum(E[i][2] for i in I)==c
        assert sorted(v for i in I for v in E[i][:2])==list(range(n))
        stats['witnesses'] += 1
    if large:
        assert k==1 and len(cuts)>=n//6-4 and max(map(len,pieces))<=20
        assert set(out)=={0,1}
        return
    assert set(out)==set(reference(n,E)(V))
    assert k==max(reference(n,[(u,v,int(i in N and c)) for i,(u,v,c) in enumerate(E)])(V))
    for A,B,P in cuts:
        assert reference(n,E)(A) and reference(n,E)(B)
        contacts = [(u,v,int((u in A|B)!=(v in A|B))) for u,v,c in E]
        assert max(reference(n,contacts)(V))<=2
        for u,v in combinations(sorted(P),2):
            assert reference(n,E)(V-A-B-{u,v})
            stats['middle deletions'] += 1
    stats['direct comparisons'] += 1


def main():
    stats = Counter()
    rng = Random(10173)
    for m in range(1,11):
        n,E,N = ladder(m)
        assert bicritical(n,E)
        check(n,E,N,stats)
        for _ in range(16):
            F = [(a,b,int(rng.randrange(4)>0) if i in N else rng.randrange(2))
                 for i,(a,b,_) in enumerate(E)]
            F.extend([(b,a,rng.randrange(2)) for a,b,c in E if not rng.randrange(20)])
            check(n,F,N,stats)
    for n in (4,6,8,10,12):
        for _ in range(30):
            F = [(a,b,rng.randrange(2)) for a,b in combinations(range(n),2)
                 if rng.randrange(3)]
            if bicritical(n,F):
                N = maximum(n,[(a,b) for a,b,c in F])[:-1]
                check(n,F,N,stats)
    for m in (20,50,100):
        check(*ladder(m),stats,large=True)
    print(stats)


if __name__=='__main__':
    main()
