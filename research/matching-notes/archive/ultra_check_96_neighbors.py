"""Tutte block search for the difference between external and column neighbours."""
from itertools import combinations
from functools import lru_cache
from random import Random

def adjlist(n,edges):
    adj=[{v^1} for v in range(2*n)]
    for x,y in edges:
        adj[x].add(y)
        adj[y].add(x)
    return adj

def minimum(n,adj,p):
    @lru_cache(None)
    def shortest(x,mask):
        v=x^1
        if v==2*n-1:return p[x//2]
        return p[x//2]+min((shortest(u,mask|(1<<(u//2))) for u in adj[v]
                           if not (mask>>(u//2)&1)), default=99999)
    return shortest(0,1)

def pathmatching(adj,L,R,audit=False):
    # Each selected source is an additional row with only its attached column.
    # Each selected target is an additional column with only its attached row.
    # Intermediate directed cycles of odd length are forbidden.
    n=len(adj)
    V=frozenset(range(n))
    @lru_cache(None)
    def pm(rem):
        if len(rem)%2:return False
        if not rem:return True
        x=min(rem)
        return any(pm(rem-{x,y}) for y in adj[x]&rem)
    @lru_cache(None)
    def find(x,rest,targets,rem):
        if x in targets:
            return go(rest,targets-{x},rem)
        return any(find(u,rest,targets,rem-{u}) for u in (adj[x]&rem)-set(rest))
    @lru_cache(None)
    def go(starts,targets,rem):
        if not starts:return pm(rem)
        x=starts[0]
        return x in rem and find(x,starts[1:],targets,rem-{x})
    def rank(U,W):
        for k in reversed(range(min(len(U),len(W))+1)):
            for u in combinations(U,k):
                for w in combinations(W,k):
                    if go(u,frozenset(w),V):
                        return k
    r=rank(L,R)
    good={i for i in L if rank(tuple(j for j in L if j!=i),R)==r}
    if audit:
        supported=good.copy()
        return r,supported,{x for x in V if x not in R and rank(L,R+(x,))>r}
    if len(good)==len(L) or len(R)==len(L) or not good:
        return
    tst=[x for x in L if x not in good and rank(L,R+(x,))>r]
    if tst: return r,good,tst

def search():
    for n in range(5,10):
        base={(a,a+1) for a in range(1,2*n-1,2)}
        other=[(x,y) for x,y in combinations(range(2*n),2)
               if y!=x^1 and (x,y) not in base]
        rng=Random(96+n)

        for k in range(1,6):
            count=0
            for extra in (combinations(other,k) if n==5 and k<=3
                          else (rng.sample(other,k) for _ in range(500))):
                adj=adjlist(n,base|set(extra))
                L=(0,2,4)
                R=(2*n-3,2*n-1)
                result=pathmatching(adj,L,R)
                if result:
                    p=[100 if i==2 else 1 for i in range(n)]
                    print(n,k,extra,result,"weight",minimum(n,adj,p),p,flush=True)
                    if minimum(n,adj,p)==sum(p):return
                count+=1
            print(n,k,count,flush=True)


def audit(n,L,R,extra):
    edges={(a,a+1) for a in range(1,2*n-1,2)} | set(extra)
    adj=adjlist(n,edges)
    r,good,S=pathmatching(adj,L,R,audit=True)
    I=set(range(2*n))
    W=set().union(*(adj[v] for v in S),good)-S
    unseen=S.copy()
    bags=[]
    while unseen:
        stack=[unseen.pop()]
        for v in stack:
            for u in adj[v]&unseen:
                unseen.remove(u)
                stack.append(u)
        if not good.intersection(stack):
            assert len(stack)%2==1
            bags.append(set(stack))
    mistaken=(set(L)-good)&S
    unusedR=S&set(R)
    true=len(L)-len(good)+len(W)+len(unusedR)-len(bags)
    assert true==r
    # Retain one F exit for each bag; carry out both deletion stages.
    def pm(rest):
        if not rest:return True
        v=min(rest)
        return any(pm(rest-{u,v}) for u in rest&adj[v])
    def check(deleted,le,ri):
        rest=I-{u for v in deleted for u in (v,v^1)}
        assert len(I-rest)<=2*r
        for x in rest&le:
            for y in rest&ri:
                assert not pm(rest-{x,y})
    from itertools import product
    options=[[u^1 for u in c if u^1 not in c] for c in bags]
    assert all(o and set(o)<=W for o in options)
    for picked in product(*options):
        stage1=W-set(picked)
        check(stage1,good,set(R)-unusedR)
        check(stage1|(set(L)-good)|unusedR,set(L),set(R))
    return r,true+len(mistaken),good,S,W,bags

if __name__=="__main__":
    search()
    print("rank, naive count, left support, internal support, internal outer neighbours, bags")
    print(audit(5,(0,2,4),(7,9),[(0,8),(1,3)]))
    rng=Random(196)
    total=errors=0
    for n in (4,5,6):
        for it in range(500):
            extra=[(x,y) for x,y in combinations(range(2*n),2)
                   if x^1!=y and rng.random()<.17]
            result=audit(n,(0,2,4),(2*n-3,2*n-1),extra)
            total+=1
            errors+=int(result[0]!=result[1])
    print("stage checks, naive count failures",total,errors)
