"""Standalone verifier for round 91: no calls to the search code."""
from itertools import combinations
from functools import lru_cache

FIVE=((0,2,4,6),(10,8,0,12),(8,14,3,16),(5,18,10,15),(6,16,13,18))
FOUR=((0,2,4),(1,8,6),(10,3,7),(11,9,5))
GRID=((5,3,1),(5,9,10),(2,10,6),(1,6,8))
SIX=((0,2,4,6,8),(10,1,16,12,14),(3,11,20,22,18),(12,24,5,19,26),(6,28,21,15,24),(22,26,17,9,28))


def build(raw,n,private=False):
    rows=[list(row) for row in raw]
    if private:
        for i,row in enumerate(rows):
            rows[i]=[n+4*i]+row+[n+4*i+3]
        n+=4*len(rows)
    neighbors=[{v^1} for v in range(n)]
    for row in rows:
        assert len({v//2 for v in row})==len(row)
        for a,b in zip(row,row[1:]):
            neighbors[a^1].add(b)
            neighbors[b].add(a^1)
    rr=[(row[0],row[-1]^1) for row in rows]
    return neighbors,rr,rows


def testmatch(nb):
    @lru_cache(None)
    def rec(vs):
        if not vs:
            return ()
        u=min(vs)
        for v in sorted(nb[u]&vs):
            out=rec(vs-{u,v})
            if out is not None:
                return ((u,v),)+out
        return None
    def pm(rm):
        assert len(set(rm))==len(rm)
        return rec(frozenset(range(len(nb)))-set(rm))
    return pm


def possible(nb,rr):
    pm=testmatch(nb)
    ok=[]
    for k in range(1,len(rr)+1):
        ok.append([subset for subset in combinations(range(len(rr)),k)
                   if pm([u for j in subset for u in rr[j]]) is not None])
    return ok


def walk(nb,s,t):
    def tail(row):
        y=row[-1]^1
        if y==t:
            yield row
            return
        for z in sorted(nb[y]):
            if z//2 not in [u//2 for u in row]:
                yield from tail(row+[z])
    return list(tail([s]))


def oddsets(nb,removed):
    free=set(range(len(nb)))-removed
    odd=[]
    while free:
        q=[free.pop()]
        for v in q:
            add=free & nb[v]
            free-=add
            q.extend(sorted(add))
        if len(q)%2:
            odd.append(q)
    return odd


def barrier(nb,removed):
    free=set(range(len(nb)))-removed
    for k in range(len(free)+1):
        for Q in combinations(sorted(free),k):
            odds=oddsets(nb,removed|set(Q))
            if len(odds)>k:
                return Q,len(odds)
    raise AssertionError


def check_model(rows,n,expected):
    nb,rr,full=build(rows,n)
    assert len({u for r in rr for u in r})==2*len(rr)
    cycle=[8,9,14,15,11] if n==20 else [0,8,9,6,7,2,1]
    assert all(v in nb[u] for u,v in zip(cycle,cycle[1:]+cycle[:1]))
    assert max(map(len,nb))<=3
    ok=possible(nb,rr)
    counts=list(map(len,ok))
    assert counts==expected
    print("vertices, edges, endpoints, successes",n,sum(map(len,nb))//2,rr,counts)
    print("subsets",ok)
    for i,j in combinations(range(len(rr)),2):
        print(i,j,"Tutte obstruction",barrier(nb,set(rr[i]+rr[j])))
    # Half a unit per designated row. Number of matching edges times
    # capacity one gives the reverse bound because all paths are long.
    if n==12:
        for I in combinations(range(len(rr)),3):
            print(I,"Tutte obstruction",barrier(nb,{v for i in I for v in rr[i]}))
    paths=[walk(nb,s,t) for s,t in rr]
    assert all(row in options for row,options in zip(full,paths))
    assert all(sum(any(v//2==i for v in row) for row in full)==2 for i in range(n//2))
    assert all(len(p)>=len(rr)-1 for options in paths for p in options)
    print("simple path counts and exact weight",list(map(len,paths)),len(rr)/2)
    return nb,rr


def grid_check():
    nb,rr,rows=build(GRID,12,True)
    ok=possible(nb,rr)
    assert list(map(len,ok))==[4,0,2,0]
    pm=testmatch(nb)
    for a,b in combinations(rr[0]+rr[3],2):
        assert pm([0,1,a,b]) is None
        assert all(any(u//2==0 for u in path) for path in walk(nb,a,b))
    assert all(0 not in {u//2 for u in r} for r in rows[1:3])
    # All four grid switches occur in the prescribed orders.
    for q,(a,b) in enumerate(((5,1),(5,10),(10,6),(1,6))):
        assert rows[q].index(a)<rows[q].index(b)
    broken=[12,5,9,10,6,8,27]
    assert all(b in nb[a^1] and b!=a for a,b in zip(broken,broken[1:]))
    assert not any(v//2==0 for v in broken)
    assert broken[0]==rr[0][0] and broken[-1]^1==rr[3][1]
    assert len({u//2 for u in broken})<len(broken)
    print("grid",rr,list(map(len,ok)),"invalid walk",broken)
    # Block the central edge. Reach 9 from 5 by a walk, but no simple path.
    remain=set(range(12))-{0,1,5,9}
    assert (nb[2]&remain)==(nb[4]&remain)=={3}


if __name__=="__main__":
    check_model(FIVE,20,[5,0,6,2,0])
    nb,rr=check_model(FOUR,12,[4,0,0,1])
    double=nb+[{v+12 for v in a} for a in nb]
    rr=rr+[(u+12,v+12) for u,v in rr]
    cnt=list(map(len,possible(double,rr)))
    assert cnt==[8,16,0,2,8,0,0,1]
    print("two copies",cnt)
    double[0].add(12)
    double[12].add(0)
    assert list(map(len,possible(double,rr)))==cnt
    assert max(map(len,double))<=3
    print("bridge variant passed")
    grid_check()
    nb,rr,_=build(SIX,30,True)
    pm=testmatch(nb)
    valid=[(i,j) for i,j in combinations(range(6),2) if pm(list(rr[i]+rr[j])) is not None]
    assert valid
    print("last six-row candidate succeeds",valid)

