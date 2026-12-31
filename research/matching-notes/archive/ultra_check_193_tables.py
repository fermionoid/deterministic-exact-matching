"""Independent finite checks for ultra_review_193.md. No external dependencies."""
from fractions import Fraction as Q

INF = float('inf')


def graph(m, connected, d=None, powers=False):
    n = 2*m
    E = {}
    for a in range(n):
        j, u = divmod(a, 2)
        for b, r, exponent in ((a, 0, 4*j+u), (a^1, 1, 4*j+u+2),
                                ((a+2) % n, 0, 4*m+a)):
            if exponent >= 4*m and not connected:
                continue
            if powers:
                w = 1 << exponent
            else:
                w = n*a+b + (d[j] if d and r and u == 0 else 0)
            assert w >= 0 and (a,b) not in E
            E[a,b] = (r,w)
    return n,E


def enumerate_all(n,E):
    # key (-1,-1) = whole graph. All omitted column choices from a single recursion.
    P = {(-1,-1): {}}
    P.update({(a,b): {} for a in range(n) for b in range(n)})
    L = [[] for a in range(n)]
    R = [[] for b in range(n)]
    for (a,b),(r,w) in E.items():
        L[a].append((b,r,w))
        R[b].append((a,r,w))
    def dfs(a,j,avail,t,cost):
        if j == n:
            b = avail.bit_length()-1
            T = P[a,b]
            lo,hi = T.get(t,(cost,cost))
            T[t] = min(cost,lo),max(cost,hi)
        elif j == a:
            dfs(a,j+1,avail,t,cost)
        else:
            for b,r,w in L[j]:
                bit = 1 << b
                if bit & avail:
                    dfs(a,j+1,avail-bit,t+r,cost+w)
    for a in range(-1,n):
        dfs(a,0,(1<<n)-1,0,0)
    return P,L,R


def interval(T,t):
    # Fractional extrema via projections of all integral matching points.
    lo,hi = T.get(t,(INF,-INF))
    for i,(a,b) in T.items():
        if i >= t:
            continue
        for j,(c,d) in T.items():
            if j > t:
                lo = min(lo,Q((j-t)*a+(t-i)*c,j-i))
                hi = max(hi,Q((j-t)*b+(t-i)*d,j-i))
    return lo,hi


def positive(m,connected,d=None):
    n,E = graph(m,connected,d)
    P,L,R = enumerate_all(n,E)
    assert set(P[-1,-1]) == set(range(0,n+1,2))
    if d:
        B = [E[2*i,2*i][1]+E[2*i+1,2*i+1][1] for i in range(m)]
        assert d[0] == d[1]
    X = {}
    for (a,b),T in P.items():
        size = n - (a != -1)
        for t in range(size+1):
            lo,hi = interval(T,t)
            true = T.get(t,(INF,-INF))[0]
            value = true
            if connected and lo != INF:
                value = sum(n*i for i in range(n) if i != a)+sum(j for j in range(n) if j != b)
            if d and (a == -1 or a//2 == b//2):
                i = a//2
                c,w = (0,0) if a == -1 else E[a^1,b^1]
                s = t-c
                free = [j for j in range(m) if j != i]
                if 0 < s < 2*len(free) and s%2:
                    h = 1 if i == 0 else 0
                    value = (w + sum(B[j] for j in free) + Q(d[h],2)
                             + sum(sorted(d[j] for j in free if j != h)[:s//2]))
            assert value <= true
            assert value == INF or 0 <= lo <= value <= hi
            if not d or d[0]%2 == 0:
                assert value == INF or int(value) == value
            if t in (0,size):
                assert value == true
            X[a,b,t] = value
    for r in range(1,n,2):
        assert X[-1,-1,r] < INF and r not in P[-1,-1]
    rows = 0
    for right,adj in enumerate((L,R)):
        for a in range(n):
            for i in range(n):
                for r in range(n+1):
                    terms = [X[-1,-1,r]] if a == i else []
                    for b,c,w in adj[i]:
                        key = (b,a,r-c) if right else (a,b,r-c)
                        terms.append(w + X.get(key,INF))
                    assert terms.count(min(terms)) >= 2, (right,a,i,r,terms)
                    rows += 1
    print('connected' if connected else ('two copies of '+str(d[0])),m,
          'rows',rows,'target',X[-1,-1,m])


def negative(m):
    n,E = graph(m,True,powers=True)
    P,L,R = enumerate_all(n,E)
    T = P[-1,-1]
    assert set(T) == set(range(0,n+1,2))
    # For each breakpoint check the global tied layers and the unique slope
    # of the corresponding honest cofactor, directly by enumerated minima.
    for i in range(m):
        x = Q(9*16**i,2)
        def active(T):
            val = min(z-x*t for t,(z,_) in T.items())
            return val,[t for t,(z,_) in T.items() if z-x*t == val]
        total,S = active(T)
        assert sorted(S) == [2*i,2*i+2]
        co,S = active(P[2*i,2*i])
        assert co + E[2*i,2*i][1] == total and S == [2*i]
    print('powers',m,'breakpoints',m,'required drop',2*m,'odd width at most',2*m-2)


if __name__ == '__main__':
    for m in (5,7):
        positive(m,False,[2,2]+list(range(3,m+1)))
        positive(m,False,[1,1]+list(range(2,m)))
        positive(m,True)
        negative(m)

