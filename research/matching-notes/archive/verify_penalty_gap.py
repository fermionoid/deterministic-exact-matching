"""Separation examples for §100.6. No generic LP solver is required."""
from functools import lru_cache
from itertools import combinations,product
from penalty_core import decompose
from unweighted import maximum


def cycles(m):
    assert m>=3 and m%2
    z = 5*m
    E = []
    for i in range(m):
        a,t,b,u,c = range(5*i,5*i+5)
        E.extend(((a,t,0),(t,b,0),(b,u,0),(u,c,0),(c,a,1),(t,z,0),(u,z,0)))
        E.extend((x,y,0) for x,y in product((a,b,c),range(0,5*i))
                 if y%5 in (0,2,4))
    return z+1,E


def paths(m,L):
    assert m>=1 and L>=3
    n = 8*m+2*L-2
    E = [(x,x+1,x%2) for x in range(8*m) if x%8!=7]
    E.extend((a,b,0) for a in range(8*m,8*m+L) for b in range(n)
             if b>a or b<8*m)
    return n,E


def both(m,L):
    n,F = paths(m,L)
    _,C = cycles(2*m+1)
    C = [(a,b,c) for a,b,c in C if a<10*m and b<10*m]
    C = [(a+n,b+n,c) for a,b,c in C]
    F.extend((a,b,0) for a,b in product(range(8*m,8*m+L),range(n,n+10*m)))
    return n+10*m,F+C


def exact(n,E):
    adj = [[] for _ in range(n)]
    for a,b,c in E:
        adj[a].append((b,c))
        adj[b].append((a,c))
    @lru_cache(None)
    def rec(s):
        if not s:
            return {0},0
        b = s&-s
        x = b.bit_length()-1
        R = s^b
        best = rec(R)[1]-1
        out = set()
        for y,c in adj[x]:
            if R>>y&1:
                spec,q = rec(R^(1<<y))
                out.update(c+w for w in spec)
                best = max(best,c+q)
        return out,best
    return rec((1<<n)-1)


def main():
    checks = 0
    for (n,E),spec,K in ([(cycles(m),{0,1},1) for m in (3,5,7)] +
                         [(paths(m,L),{0,1,2,3},m+2)
                          for m in (1,2,3,7) for L in (3,4,5)] +
                         [(both(m,L),{0,1,2,3},m+2)
                          for m in (1,2,4) for L in (3,4,5)]):
        assert decompose(n,E)['K']==K
        if n<=26:
            assert exact(n,E)==(spec,K)
            for x,y in combinations(range(n),2):
                edges = [(a,b) for a,b,c in E if x not in (a,b) and y not in (a,b)]
                assert 2*len(maximum(n,edges))==n-2
                checks += 1
    print('24 structural checks,',checks,'two-vertex deletions')


if __name__=='__main__':
    main()
