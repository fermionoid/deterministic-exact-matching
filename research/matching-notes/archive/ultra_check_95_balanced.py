"""Round 95. Three rows and three columns; all nine six-deletions fail.
Enumerate perfect matching feasibility directly by branching on a smallest
available neighbourhood. No reliance on a barrier or on the flow argument.
"""
from itertools import combinations, product
from functools import lru_cache
from collections import Counter

def build():
    adj = []
    def edge(u,v):
        assert u!=v
        adj[u].add(v)
        adj[v].add(u)
    def pair():
        u=len(adj)
        adj.extend([set(),set()])
        edge(u,u+1)
        return (u,u+1)
    cycle=[pair() for _ in range(9)]
    for u,v in zip(cycle,cycle[1:]+cycle[:1]):
        edge(u[1],v[0])
    def route(first,length):
        s,t=pair(),pair()
        word=sum([cycle[j%9] for j in range(first,first+length)],())
        edge(s[1],word[0])
        edge(word[-1],t[0])
        return s+word+t
    A=[]
    for i in range(3):
        P=route(3*i+2,2)
        R=route(3*i+7,1)
        u,v=pair()
        for p,w in ((P,u),(R,v)):
            edge(p[1],w)
            edge(p[-2],w)
        edge(P[-1],R[-2])
        edge(R[-1],P[-2])
        A.append((P,R))
    B=[(route(3*i,3),) for i in range(3)]
    return adj,A,B

def audit():
    adj,A,B=build()
    mask=[sum(1<<u for u in row) for row in adj]
    whole=(1<<len(adj))-1
    @lru_cache(None)
    def perfect(live):
        if not live:
            return True
        scan=live
        least=len(adj)+1
        while scan:
            u=scan&-scan
            scan-=u
            nb=mask[u.bit_length()-1]&live
            d=nb.bit_count()
            if d<least:
                least,root,choices=d,u,nb
                if d==0:
                    return False
        while choices:
            v=choices&-choices
            choices-=v
            if perfect(live^root^v):
                return True
        return False
    def feasible(T):
        return perfect(whole^sum(1<<x for x in T))
    def ends(item):
        return sum(((path[0],path[-1]) for path in item),())
    def used(item):
        return {v//2 for path in item for v in path}
    def check(table):
        freq=Counter()
        for item in table:
            assert 2*len(used(item))==sum(map(len,item))
            for path in item:
                assert len(path)%2==0
                for k,(u,v) in enumerate(zip(path,path[1:])):
                    assert v in adj[u] and ((u^1==v)==(k%2==0))
            freq.update(used(item))
        assert max(freq.values())==1
        return max(freq.values()),len(table)
    print("vertices edges",len(adj),sum(map(len,adj))//2)
    print("max loads",check(A),check(B))
    for u,v in combinations(A+B,2):
        assert all(t//2 not in used(v) for t in ends(u))
        assert all(t//2 not in used(u) for t in ends(v))
    print("i j terminals  #PM-feasible size-4 subsets  #PM-feasible size-6 subsets")
    for (i,a),(j,b) in product(enumerate(A),enumerate(B)):
        T=ends(a+b)
        assert len(set(T))==6 and len(used(a)&used(b))==1
        c4=sum(feasible(U) for U in combinations(T,4))
        c6=int(feasible(T))
        print(i,j,T,c4,c6)
        assert (c4,c6)==(15,0)
        assert all(feasible(U) for U in combinations(ends(a),2))
        assert feasible(ends(b))
    print("subsets memoized",perfect.cache_info().currsize)

if __name__=='__main__':
    audit()

