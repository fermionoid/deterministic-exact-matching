"""Compute all valuations needed by a triangle via shortest disjoint path systems
in the complementary determinant. Independent exact rational PM ranks and hole costs.
"""
from functools import lru_cache
from itertools import combinations
from fractions import Fraction
from collections import Counter

def graph(n):
    a,b=2*n,2*n+1
    V=frozenset(range(b+1))
    E={(i,i^1) for i in range(0,b,2)}
    E.update((i,j) for i in range(a) for j in (a,b))
    E.update((i,i+3) for i in range(0,a-2,2))
    E.update((i+1,i+2) for i in range(0,a-2,2))
    E=sorted(E)
    adj=[set() for i in V]
    for u,v in E:adj[u].add(v);adj[v].add(u)
    @lru_cache(None)
    def pm(T):
        if not T:return (frozenset(),)
        u=min(T)
        return tuple(W|{(u,v)} for v in adj[u]&T for W in pm(T-{u,v}))
    def move(W):return n+1-sum(i^1==j for i,j in W)
    h=max(min(map(move,pm(V-{i,j}))) for i,j in combinations(V,2))
    assert h==3
    basis={};hist=Counter()
    for cost,Q in sorted(((move(W),W) for W in pm(V)),key=lambda t:t[0]):
        row={e:Fraction(1) for e in Q if e[0]^1!=e[1]}
        while row:
            i=min(row);v=row[i]
            if i not in basis:
                basis[i]={j:x/v for j,x in row.items()};hist[cost]+=1
                break
            for j,x in basis[i].items():
                y=row.get(j,0)-v*x
                if y:row[j]=y
                else:row.pop(j,None)
    assert max(hist)==3 and len(basis)==len(E)-len(V)
    # Shortest complement determinant, one outgoing and one incoming incidence
    # except for missing rows/columns; replace every surviving even cycle by doubled pair.
    inf=10**6
    @lru_cache(None)
    def cost(T,X,Y):
        if not X:return min([inf]+[sum(2*(i^1!=j) for i,j in W) for W in pm(T)])
        if X&Y:
            v=min(X&Y)
            return cost(T-{v},X-{v},Y-{v})
        v=min(X)
        return route(T-{v},v,X-{v},Y)
    @lru_cache(None)
    def route(T,v,X,Y):
        d=inf
        for u in adj[v]&(T-X):
            t=cost(T-{u},X,Y-{u}) if u in Y else route(T-{u},u,X,Y)
            d=min(d,t+(u!=v^1))
        return d
    def H(R):
        first=max(min(cost(V,R,frozenset((i,j,k))) for j,k in combinations(adj[i],2)) for i in V-R)
        second=max(min(cost(V,frozenset(r),frozenset((u,v))) for r in combinations(R,2)) for u,v in E)
        return first,second
    T=[frozenset((i,j,k)) for i,j,k in combinations(V,3) if j in adj[i] and k in adj[i]&adj[j]]
    ex=H(frozenset((a,b,0)))
    assert ex[0]<inf and ex[1]<=2
    low=min(max(H(R)) for R in T)
    assert low>=(n-1)//2-1
    print(n,h,dict(hist),ex,low,len(T),flush=True)
    for cache in (route,cost,pm):cache.cache_clear()
if __name__=='__main__':
    for n in range(2,8):graph(n)

