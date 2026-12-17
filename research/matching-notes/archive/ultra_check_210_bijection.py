"""End-to-end test vs original matching enumeration and core alternating cycles."""
from dataclasses import replace
from itertools import combinations
import third_turn as tt

def edge(x,y):return (min(x,y),max(x,y))
def original(n,E,r):
    if n%2 or n>2*len(E):return set()
    return {X for X in combinations(range(len(E)),n//2)
        if sum(E[i][2] for i in X)==r and sorted(y for i in X for y in E[i][:2])==list(range(n))}

def core_solutions(h,U,V,t):
    # Matching V is the reason ordinary alternating simple cycles suffice here.
    g=[[[] for _ in range(h)] for _ in range(2)]
    for i,X in enumerate([U,V]):
        for a,b in X:g[i][a].append(b);g[i][b].append(a)
    assert max(map(len,g[1]))<=1
    all_cycles=[]
    def step(path,used):
        i=path[-1]
        for j in g[(len(path)-1)%2][i]:
            if j==path[0] and len(path)%2==0:
                a=path[::2];b=path[1::2]
                all_cycles.append((frozenset(path),{edge(x,y) for x,y in zip(a,b)},
                                   {edge(x,y) for x,y in zip(b,a[1:]+a[:1])}))
            elif j>path[0] and j not in used:
                step(path+[j],used|{j})
    for i in range(h):step([i],{i})
    def pack(lo,taken,X,Y):
        if len(taken)==t:yield X,Y;return
        for j in range(lo,len(all_cycles)):
            w,u,v=all_cycles[j]
            if len(taken)+len(w)<=t and taken.isdisjoint(w):
                yield from pack(j+1,taken|w,X|u,Y|v)
    yield from pack(0,set(),set(),set())

def check(n,E,r,tail=False):
    want=original(n,E,r)
    obj=tt.build(n,iter(E),r)
    R=obj.reduction
    I=R.instance
    if tail:
        # Valid endpoint allocation forced to the final slot at the second endpoint.
        assert len(E)==1 and n==2 and r==0
        port=(0,4*I.q+1)
        I=replace(I,ports=(port,),A=I.A[:-1]+(port,))
        O=tt.wire(I.h,I.A,I.B,I.t)
        obj=replace(obj,reduction=replace(R,instance=I),order=O,p=tt.shift(O))
    O=obj.order;p=obj.p;D=len(p)
    assert 0<2*obj.d<D and D%2==1
    assert all(i!=j and p[p[j]]==i for i,j in enumerate(p))
    assert D==3*I.h+96*(I.t+2)*(3*I.h-len(I.A)-len(I.B))
    # Extract only actual old-old edges on the output circles.
    def old_edges(Z):
        F={}
        for i,x in enumerate(Z):
            a,u=O[x];b,v=O[Z[(i+1)%D]]
            if a==b==0 and max(u,v)<I.h:
                F[edge(u,v)]=i
        return F
    U=old_edges(range(D));V=old_edges(p)
    assert set(U)==set(I.A) and set(V)==set(I.B) and not (U.keys()&V.keys())
    # Direct edge-disjointness test for all three cycles.
    for i,j in enumerate(p):
        assert (p[(i+1)%D]-j)%D not in (1,D-1)
    full=set()
    for X,Y in core_solutions(I.h,U,V,I.t):
        s=tuple(sorted(V[e] for e in Y))
        z=tuple(sorted(U[e] for e in X))
        assert len(s)==len(z)==obj.d
        assert tt.selected(p,reversed(s))==z
        assert s not in full
        full.add(s)
    lifted={obj.lift(reversed(M)):M for M in want}
    assert set(lifted)==full and len(lifted)==len(want)
    for s,M in lifted.items():
        assert obj.recover(reversed(s))==M
    print('input',n,len(E),r,'tail' if tail else 'std','D',D,'solutions',len(full))

if __name__=='__main__':
    instances=[
        (0,[],0),(0,[],1),(3,[(0,1,1),(1,2,0)],1),
        (2,[(0,0,0),(1,1,1)],0),(2,[(0,1,1)],-1),
        (10**50,[(0,1,0)],1),(2,[(0,1,0)],0),
        (2,[(0,1,1)],0),(2,[(1,0,1)],1),
        (2,[(0,0,1),(1,0,0),(0,1,1),(0,1,1),(1,1,0)],1),
        (4,[(0,1,0),(1,2,1),(2,3,0),(3,0,1)],1),
        (4,[(0,1,1),(0,2,0),(0,3,0),(1,2,1),(1,3,1),(2,3,0)],1),
        (4,[(0,1,1),(0,2,0),(0,3,0)],1),
        (6,[(0,1,1),(2,3,1),(4,5,1)],3)]
    for n,E,r in instances:check(n,E,r)
    check(2,[(0,1,0)],0,True)
