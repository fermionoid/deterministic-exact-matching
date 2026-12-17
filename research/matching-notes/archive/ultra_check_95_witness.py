"""Verifiable small Tutte certificates in the cyclic model.
Every path has its private first and last F-edge in the actual graph.
Delete their outer endpoints.  The two remaining inner stubs force the
first/last contact vertices used by the path, unless those vertices collide.
All inactive private edges are forced.  Only then compress to this script.
"""
from functools import lru_cache
from itertools import combinations
from sys import argv

def build(t,w,z,signs):
    n=len(w)
    assert len(z)==n==len(signs)
    assert sorted(w)==sorted(z)==list(range(n))
    adj=[{i^1} for i in range(2*n*n)]
    def path(entries):
        out=tuple(v for u in entries for v in (u,u^1))
        assert len(set(out))==len(out)
        for v,u in zip(out[1::2],out[2::2]):
            adj[v].add(u)
            adj[u].add(v)
        return out
    A=[]
    for i in range(n):
        a=[2*(i*n+(i+k)%n) for k in w]
        A.append((path(a[:t]),path(a[t:])))
    Q=[path([2*(((j-k)%n)*n+j)+(s=='-') for k,s in zip(z,signs)]) for j in range(n)]
    assert sorted(u for item in A for p in item for u in p)==list(range(len(adj)))
    assert sorted(u for p in Q for u in p)==list(range(len(adj)))
    return adj,A,Q

def odd(adj,removed):
    left=set(range(len(adj)))-set(removed)
    out=[]
    while left:
        comp=[left.pop()]
        for v in comp:
            for u in adj[v]&left:
                comp.append(u)
                left.remove(u)
        if len(comp)%2:
            out.append(comp)
    return out

def find(adj,T):
    # Search only. The returned set is checked by connected components.
    vertices=set(range(len(adj)))-T
    @lru_cache(maxsize=150000)
    def pm(gone):
        req={v^1 for v in gone}-gone
        if not req:return True
        x=min(req,key=lambda v:len(adj[v]-gone))
        return any(pm(gone|{x,u}) for u in adj[x]-gone)
    assert not pm(frozenset(T))
    D=set()
    for x in sorted(vertices):
        if x in D:continue
        for y in sorted(vertices-{x}):
            if pm(frozenset(T|{x,y})):
                D.update((x,y))
                break
    return set().union(*(adj[x] for x in D))-D-T

def run(t,word,Z,signs,witnesses=None):
    adj,A,Q=build(t,list(map(int,word)),list(map(int,Z)),signs)
    n=len(A)
    print("orders",t,word,Z,signs,"actual vertices",len(adj)+12*n,
          "actual edges",sum(map(len,adj))//2+12*n,flush=True)
    for i,(p,r) in enumerate(A):
        for j,q in enumerate(Q):
            ends=[u for path in (p,r,q) for u in (path[0],path[-1])]
            T=set(ends)
            if len(T)<6:
                if i==0:print(j,"forced collision",ends,flush=True)
                continue
            if witnesses is None:
                if i:continue
                S=find(adj,T)
            else:
                S={2*(((e//2//n+i)%n)*n+(e//2%n+i)%n)+e%2
                   for e in witnesses[(j-i)%n]}
            assert not S&T
            o=odd(adj,T|S)
            assert len(o)==len(S)+2
            if i==0: print(j,"removed",ends,"S",sorted(S),"odd",len(o),flush=True)

if __name__=="__main__":
    if len(argv)==5:
        run(int(argv[1]),*argv[2:])
    else:
        run(2,"01234","02431","+++++",{
            2:[26],3:[6,14,29,34,44,46,49],4:[6,10,20,22,34,40,46]})
        run(3,"012345","013245","+--+++",{
            1:[3,16,29,54,66,68],2:[2,12,24,26,37,48,54,61,71],
            3:[12,24,26,29,48,68,71],4:[8,21,23,24,26,30,32,43,45,48,58,71]})

