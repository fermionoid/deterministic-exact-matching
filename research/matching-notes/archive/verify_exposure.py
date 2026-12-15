"""Independent subset checks for exposure.py and the forbidden flats."""
from collections import Counter
from itertools import combinations,product
from random import Random
from exposure import (Shore, representatives, spectrum, internal_representatives,
                      marked_spectrum)


def subsets(S):
    S = sorted(S)
    for size in range(len(S)+1):
        for pts in combinations(S,size):
            yield frozenset(pts)


def costs(V,edges):
    if not V:
        return {0}
    u = min(V)
    out = set()
    for a,b,c in edges:
        if u in (a,b) and a!=b and a in V and b in V:
            out.update(c+w for w in costs(V-{a,b},edges))
    return out


def check_shore(n,edges,ports,stats):
    S = Shore(n,edges,ports)
    V = frozenset(range(n))
    weighted = [(u,v,0) for u,v in edges]
    sets = list(subsets(ports))
    feasible = {T for T in sets if costs(V-T,weighted)}
    d = max(map(len,feasible),default=-1)
    assert S.d == d
    stats['shores'] += 1
    if d < 0:
        return S,{}
    bases = [T for T in feasible if len(T)==d]
    good = {}
    for T in sets:
        assert (S.complete(T) is not None) == (T in feasible)
        assert S.independent(T) == any(T <= B for B in bases)
        good[T] = {x for x in ports-T if T|{x} in feasible}
        Z = ports-good[T]
        r = max(len(B & Z) for B in bases)
        for x in good[T]:
            assert max(len(B & (Z|{x})) for B in bases) == r+1
        stats['tested flats'] += 1
    return S,good


def check(n,m,E,F,C,stats):
    X,A = check_shore(n,E,frozenset(u for u,v,c in C),stats)
    Y,B = check_shore(m,F,frozenset(v for u,v,c in C),stats)
    keep = representatives(X,Y,C)
    stats['removed'] += len(C)-len(keep)
    if X.d >= 0 and Y.d >= 0:
        for P,Q in product(A.values(),B.values()):
            if P and Q:
                assert {c for u,v,c in C if u in P and v in Q} == {
                    C[i][2] for i in keep if C[i][0] in P and C[i][1] in Q}
                stats['extension contexts'] += 1
    def joint(I,J,K):
        return ([(u,v,0) for u,v in I]+[(u+n,v+n,0) for u,v in J]+
                [(u,v+n,c) for u,v,c in K])
    truth = costs(frozenset(range(n+m)),joint(E,F,C))
    out = spectrum(n,E,m,F,C)
    assert truth == set(out)
    for cost,(ids,L,R) in out.items():
        edges = joint([E[i] for i in L],[F[i] for i in R],[C[i] for i in ids])
        assert sorted(v for a,b,c in edges for v in (a,b)) == list(range(n+m))
        assert cost == sum(c for a,b,c in edges)
        stats['witnesses'] += 1
        if len(ids)<min(X.d,Y.d):
            stats['below both maxima'] += 1
    stats['graphs'] += 1


def check_marked(n,E,C,stats):
    V = frozenset(range(n))
    N = frozenset(x for a,b,c in C if a!=b for x in (a,b))
    H = [(a,b,0) for a,b in E]
    shore = Shore(n,E,N)
    keep = internal_representatives(shore,C)
    truth = costs(V,H+C)
    ans = marked_spectrum(n,E,C)
    assert truth == set(ans)
    for c,(I,J) in ans.items():
        edges = [C[i] for i in I]+[H[i] for i in J]
        assert sorted(x for a,b,cost in edges for x in (a,b)) == list(range(n))
        assert sum(cost for a,b,cost in edges)==c
        stats['marked witnesses'] += 1
    feasible = {S for S in subsets(N) if costs(V-S,H)}
    def extensions(T,ids):
        return {c for i in ids for a,b,c in (C[i],)
                if a!=b and a not in T and b not in T and (T|{a,b}) in feasible}
    for T in subsets(N):
        assert extensions(T,range(len(C)))==extensions(T,keep)
        stats['marked contexts'] += 1
    stats['marked removed'] += len(C)-len(keep)
    stats['marked graphs'] += 1


def main():
    rng = Random(490035)
    stats = Counter()
    for n in range(5):
        for edges in subsets(combinations(range(n),2)):
            for ports in subsets(range(n)):
                check_shore(n,list(edges),ports,stats)
    for n,m in ((0,0),(0,2),(1,3),(2,2),(2,4)):
        for X in subsets(combinations(range(n),2)):
            for Y in subsets(combinations(range(m),2)):
                for I in subsets(product(range(n),range(m))):
                    C = [(i,j,(3*i+j)%2) for i,j in sorted(I)]
                    check(n,m,list(X),list(Y),C,stats)
    for _ in range(600):
        n,m = rng.randrange(1,6),rng.randrange(1,6)
        def internal(k):
            return [(a,b) for a,b in combinations(range(k),2) if rng.randrange(3)]
        C = [(u,v,rng.choice([-2,0,3])) for u,v in product(range(n),range(m))
             if rng.randrange(2)]
        if C:
            C.append(C[0])
            C.append((C[0][0],C[0][1],1<<100))
        check(n,m,internal(n),internal(m),C,stats)
    for n in (0,2,4):
        for E,C in product(subsets(combinations(range(n),2)),repeat=2):
            check_marked(n,list(E),[(a,b,1) for a,b in C],stats)
    for _ in range(900):
        n = rng.choice([3,5,6,8])
        C = [(a,b,rng.choice([-3,0,2])) for a,b in combinations(range(n),2)
             if rng.randrange(3)]
        if C:
            C.extend([C[0],(C[0][1],C[0][0],1<<80),(0,0,1)])
        check_marked(n,internal(n),C,stats)
    # A triangular bipartite table has distinct neighborhoods and
    # unbounded rectangle cover number, but directed induced matching <= 2.
    for a in (4,7,10):
        C = [(i,j+a,1) for j in range(a) for i in range(j+1)]
        E = [(i,j) for i in range(2*a) for j in range(2*a,4*a-4)]
        E += list(combinations(range(2*a),2))
        H = Shore(4*a-4,E,range(2*a))
        assert H.d == 4
        keep = internal_representatives(H,C)
        assert len(keep) <= 32 and set(marked_spectrum(4*a-4,E,C)) == {0,1,2}
        print('chain size',a,'kept',len(keep),'of',len(C))
    for n,d in ((6,2),(10,4),(12,6)):
        # Hard for one-end substitutions, easy for simultaneous replacements.
        C = [(i,i+1,1) for i in range(0,n,2)]
        E = [(i,j) for i in range(n) for j in range(n,2*n-d)]
        E += list(combinations(range(n),2))
        H = Shore(2*n-d,E,range(n))
        assert H.d == d
        assert len(internal_representatives(H,C)) == n//2
        assert set(marked_spectrum(2*n-d,E,C)) == set(range(d//2+1))
        def survives(T,t):
            return any(a not in T and b not in T for a,b,c in C[:t])
        assert all(survives(T,d-1) for T in subsets(range(n))
                   if len(T)%2==0 and len(T)<=d-2)
        missed = frozenset(range(0,2*(d-2),2))
        assert not survives(missed,d-2) and survives(missed,n//2)
        print('pair table',n//2,'rank',d,'optimal size',d-1)
    print(stats)


if __name__=='__main__':
    main()
