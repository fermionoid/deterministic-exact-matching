"""Independent checks. Complementary determinants by permutation, linkages by path stripping."""
from itertools import combinations,permutations,product
from collections import Counter
from functools import lru_cache
from random import Random

def test(n,edges,m,count,allsets=False):
    V=frozenset(range(n))
    ed={}
    for i,(u,v,c) in enumerate(edges):
        for key in [(u,v),(v,u)]:ed.setdefault(key,[]).append(i)
    cost={e:min(edges[i][2] for i in IDS) for e,IDS in ed.items()}
    inf=10**9
    @lru_cache(None)
    def match(T):
        if not T:return 0
        u=min(T)
        return min([inf]+[2*cost[u,v]+match(T-{u,v}) for v in T if (u,v) in cost])
    @lru_cache(None)
    def link(T,X,Y):
        if not X:return match(T)
        if X&Y:
            v=min(X&Y)
            return link(T-{v},X-{v},Y-{v})+2*m[v]
        s=min(X)
        def grow(S,u):
            best=inf
            for v in S-X:
                if (u,v) not in cost:continue
                if v in Y:
                    d=link(S-{v},X-{s},Y-{v})+m[v]
                else:d=grow(S-{v},v)
                best=min(best,d+cost[u,v])
            return best
        return m[s]+grow(T-{s},s)
    for k in (1,2,3):
        sets=list(map(frozenset,combinations(range(n),k)))
        pairs=product(sets,sets) if allsets else ((rng.choice(sets),rng.choice(sets)) for _ in range(7))
        for X,Y in pairs:
            rows=sorted(V-Y);cols=sorted(V-X)
            poly=Counter()
            for perm in permutations(cols):
                J=list(zip(rows,perm))
                if not all(pair in ed for pair in J):continue
                sign=(-1)**(sum(i>j for i,j in J)+sum(i>j for i,j in combinations(perm,2)))
                for t in product(*(ed[pair] for pair in J)):poly[tuple(sorted(t))]+=sign
            d=min(inf,link(V,X,Y))
            for prime in [0,2,3]:
                md=min([inf]+[sum(edges[i][2] for i in t)+sum(m[v] for v in X)+sum(m[v] for v in Y)
                              for t,z in poly.items() if (z%prime if prime else z)])
                assert md==d,(X,Y,edges,d,md)
            count['cases']+=1
            if X&Y:count['overlap']+=1
            if d==inf:count['no_link']+=1
if __name__=='__main__':
    rng=Random(6100);count=Counter()
    for mask in range(16):
        m=[1,3,0,2]
        E=[(0,1,0),(2,3,0),(0,1,1)]+[(i,j,m[i]+m[j]) for t,(i,j) in enumerate(product((0,1),(2,3))) if mask>>t&1]
        test(4,E,m,count,True)
    for _ in range(200):
        m=[rng.randrange(5) for i in range(6)]
        E=[(0,1,0),(2,3,0),(4,5,0)]
        for i,j in combinations(range(6),2):
            if rng.random()<.45:E.append((i,j,rng.randint(0,m[i]+m[j])))
        test(6,E,m,count)
    print(count)

