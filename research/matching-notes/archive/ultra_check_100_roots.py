"""Test the simultaneous source exclusions in 1.4 and the cycle cancellation step."""
from itertools import combinations
from collections import Counter
from random import Random
rng=Random(1004)
def sets(items,bound):
    return [frozenset(x) for r in range(bound+1) for x in combinations(sorted(items),r)]

def reach(target,vertices,adj,Z):
    seen=set(target)-Z
    todo=list(seen)
    for u in todo:
        for v in adj[u]:
            if v not in seen and v not in Z:
                todo.append(v)
                seen.add(v)
    return seen&vertices

def profiles(Y,R,E,g,t):
    # Dual to enumerating removed starting sets: for each small vertex cut
    # count which starts would have to be excluded. They remain in the graph.
    adj={u:set() for u in Y|R}
    for u,v in E:adj[v].add(u)
    cuts=sets(Y|R,t-1)
    rank={}
    for U in sets(R,len(R)):
        r=s=t
        for Z in cuts:
            if len(Z)>=max(r,s):break
            H=reach(U,Y,adj,Z)
            if len(H)<=g:r=min(r,len(Z))
            if len(H)<=2*g:s=min(s,len(Z))
        assert r==s
        rank[U]=r
    assert all(rank[X]+rank[W]>=rank[X|W]+rank[X&W] for X in rank for W in rank)
    return rank

def test_robust():
    # h=2, g=4 for the submodularity test. The core remains strongly
    # connected after one fault. There are at most 2 peripheral starts.
    # Thus any two disjoint 4-subsets have two disjoint paths both ways.
    t,g=2,4
    Y=set(range(16))
    R=set(range(16,21))
    tested=0
    mixed=0
    for j in range(200):
        n=16-(j%3)
        arcs={(v,(v+a)%n) for v in range(n) for a in (1,2)}
        arcs.update((x,r) for x in Y for r in R if rng.random()<.12)
        arcs.update((x,rng.randrange(n)) for x in range(n,16))
        rank=profiles(Y,R,arcs,g,t)
        roots={r:rng.choice([0,1,1,2,3]) for r in R}
        def rk(U):return min(2,len({roots[r] for r in U}-{0}))
        success=any(rk(U)==2 and rank[U]==2 for U in rank if len(U)==2)
        assert success==(min(rk(U)+rank[frozenset(R-U)] for U in rank)==2)
        tested+=success
        mixed+=len({rank[U] for U in rank if len(U)==1})>1
    print("robust ranks checked, found common pairs, nonconstant singleton ranks",200,tested,mixed)

def cancel():
    # m=65 gives the exact value in the text at h=2.
    m=65
    a=lambda i:2*i
    b=lambda i:2*i+1
    r1,r2=2*m,2*m+1
    starts=set(range(2*m))
    F=Counter()
    for i in range(m):
        u,v=(0,2) if i%2==0 else (2,0)
        x,y=(r1,r2) if i%2==0 else (r2,r1)
        P=([a(i)] if a(i)!=u else [])+[u,v,x]
        Q=[b(i),y]
        assert len(set(P+Q))==len(P+Q)
        for path in (P,Q):F.update(zip(path,path[1:]))
    def check():
        enter=Counter()
        leave=Counter()
        for (u,v),val in F.items():
            assert val>=0
            enter[v]+=val;leave[u]+=val
        assert all(leave[u]==enter[u]+1<=m for u in starts)
        assert enter[r1]==enter[r2]==m
    check()
    c=min(F[0,2],F[2,0])
    assert c==32
    F[0,2]-=c;F[2,0]-=c
    check()
    graph={u:set() for u in range(2*m+2)}
    topo=list(range(3,2*m))+[1,0,2,r1,r2]
    for (u,v),val in F.items():
        if val:
            assert topo.index(u)<topo.index(v)
            graph[v].add(u)
    sizes=[len(reach({r1,r2},starts,graph,Z)) for Z in sets(set(topo),1)]
    assert min(sizes)>=m
    # A numerical nonzero 4-minor certifies generic rank 4 after specializing
    # only the non-flow arcs to zero. Set the remaining arc variables to one.
    q={r1:(1,0),r2:(0,1)}
    for u in reversed(topo[:-2]):
        q[u]=tuple(sum(q[v][j] for v in q if u in graph[v]) for j in (0,1))
    assert len({q[r] for r in starts})>=2
    piv={}
    for i in sorted(starts):
        x,y=q[i]
        v=[x,y,i*x,i*y]
        for j,row in piv.items():
            v=[row[j]*s-v[j]*t for s,t in zip(v,row)]
        if any(v):
            piv[next(j for j,w in enumerate(v) if w)]=v
    assert len(piv)==4
    print("batches, starts, cancelled cycles, minimum reachable after 1 cut, tensor rank",
          m,len(starts),c,min(sizes),len(piv))

if __name__=="__main__":
    test_robust()
    cancel()

