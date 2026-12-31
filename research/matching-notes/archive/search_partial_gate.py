"""Refinement of the separating-cut module search by forbidden mode constraints."""
from z3 import *
from itertools import combinations
from functools import lru_cache
from time import time

def search(n, target, allow_x_connectors=True, timeout=5000, rounds=3000):
    t=time()
    s=Solver();s.set("timeout",timeout)
    A = [2*i+1+(i%2) for i in range(n)]
    B = [2*i+2-(i%2) for i in range(n)]
    l,r=0,2*n+1
    x,y=-1,r+1
    V=A+B
    edges={}
    red=set()
    for i in range(r):
        edges[i,i+1]=BoolVal(True)
        if i%2:red.add((i,i+1))
    extras=[]
    for group,hub in [(A,x),(B,y)]:
        for i in group:
            edges[tuple(sorted((hub,i)))]=Bool('h%d'%i)
        for i,j in combinations(group,2):
            if (i-j)%2==0:
                edges[i,j]=Bool('e%d_%d'%(i,j))
                extras.append((i,j))
    for i,j in extras:
        for h,k in extras:
            if (i-h)%2 and i<h<j<k:
                s.add(Not(And(edges[i,j],edges[h,k])))
    if allow_x_connectors:
        edges[x,l]=Bool('lx');edges[x,r]=Bool('rx')
    def near(G,i):
        incident={j:[] for j in G if j!=i}
        for (a,b),enabled in edges.items():
            if a in incident and b in incident:
                q=Bool('z%d_%d_%d'%(a,b,i))
                s.add(Implies(q,enabled))
                incident[a].append(q);incident[b].append(q)
        for v,L in incident.items():
            if not L:s.add(False)
            else:s.add(PbEq([(z,1) for z in L],1))
    for a,b in zip(A,B):
        if target == n-1:
            s.add(Not(And(edges[x,a],edges[b,y])))
            if a in (A[0],A[-1]):s.add(Not(edges[b,y]))
        near([l,r,x]+A,a)
        near([y]+B,b)
    for turn in range(rounds):
        ans=s.check()
        if ans!=sat:
            print(n,target,turn,ans,time()-t,flush=True);return False
        m=s.model()
        adj={v:[] for v in range(x,y+1)}
        for e,b in edges.items():
            if is_true(m.eval(b)):
                u,v=e
                adj[u].append((v,e));adj[v].append((u,e))
        @lru_cache(None)
        def f(S):
            if not S:return {0:()}
            u=min(S,key=lambda j:sum(v in S for v,e in adj[j]))
            R={}
            for v,e in adj[u]:
                if v not in S:continue
                for k,T in f(S-{u,v}).items():
                    j=k+(e in red)
                    w=T if is_true(edges[e]) else (e,)+T
                    if j not in R or len(w)<len(R[j]):R[j]=w
            return R
        S=frozenset(V)
        bad=[]
        X,Y=[],[]
        for i in [l,r]:
            X.append(f(S|{i,x}));Y.append(f(S|{i,y}))
        for F in (f(S|{x,y}),f(S|{x,y,l,r})):
            if target in F:bad.append(F[target])
        for d in range(2):
            for h in range(2):
                for nx,U in X[d].items():
                    ny=(target-nx)%n
                    if ny in Y[h]:
                        bad.append(U+Y[h][ny])
        if not bad:
            print('SUCCESS',n,target,turn,flush=True)
            for L,h in [(A+[l,r],x),(B,y)]:
                print([i for i,a in enumerate(L) if (a,h) in edges or (h,a) in edges
                       if is_true(m.eval(edges[tuple(sorted((a,h)))]))],
                      [(L.index(i),L.index(j)) for i,j in extras if i in L and is_true(m.eval(edges[i,j]))])
            print('X,Y',list(map(sorted,X)),list(map(sorted,Y)));return True
        for Q in bad:s.add(Or([Not(edges[e]) for e in set(Q)]))
    print('inconclusive',n,target)

if __name__=="__main__":
    for n in range(6,31,2):
        for v in reversed(range(3,n,2)):
            if search(n,v):quit()
