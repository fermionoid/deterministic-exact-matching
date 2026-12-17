"""Two fixed end modes with an absent odd partial size."""
from z3 import *
from itertools import combinations
from time import time

def search(n, skip=True, timeout=10000):
    t=time()
    s=Solver();s.set('timeout',timeout)
    A = [2*i+1+(i%2) for i in range(n)]
    B = [2*i+2-(i%2) for i in range(n)]
    l,r=0,2*n+1
    x,y=-1,r+1
    V=A+B
    edges={}
    for i in range(r):
        edges[i,i+1]=BoolVal(True)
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
    edges[x,l]=BoolVal(True);edges[x,r]=BoolVal(True)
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
        if skip:
            s.add(Not(And(edges[x,a],edges[b,y])))
            if a in (A[0],A[-1]):s.add(Not(edges[b,y]))
        near([l,r,x]+A,a)
        near([y]+B,b)
    ans=s.check()
    print(n,ans,time()-t,flush=True)
    if ans==sat:
        m=s.model()
        for L,h in [(A,x),(B,y)]:
            print([i for i,a in enumerate(L) if is_true(m.eval(edges[tuple(sorted((a,h)))]))],
                  [(L.index(i),L.index(j)) for i,j in extras if i in L and is_true(m.eval(edges[i,j]))])
        return True

if __name__=='__main__':
    for n in range(4,26,2):
        if search(n):break
