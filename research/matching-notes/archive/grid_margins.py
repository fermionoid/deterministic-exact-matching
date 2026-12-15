"""Tests of greedy/weak merge order using min-marginal prices."""
from grid_cycle import *

def fail(g,a,weak=True):
    n=len(g)
    rows=[[None]*n for i in range(n)]
    for i in range(n):rows[i][0]=()
    for t in range(1,n):
        for i in range(n):
            if g[i][t]<0:continue
            h=max(a[(i+j)%n] for j in range(t))
            for j in range(t):
                u=(i+j)%n;c=(u+1)%n
                if a[u]==h and rows[i][j]!=None and rows[c][t-j-1]!=None:
                    rows[i][t]=(u,rows[i][j],rows[c][t-j-1])
                    break
    return not any(row[-1]!=None and (not weak or a[(i-1)%n]==max(a)) for i,row in enumerate(rows))

def marg(A):
    g,XX,YY=grid(A)
    full=allcovers(A.n,A.E)
    T={m:A.cost(m) for m in full}
    D=[min(T[m] for m in T if m&e) for e in YY]
    B=[min(T[m] for m in T if not m&e) for e in XX]
    neg=lambda v:[(-c,-m) for c,m in v]
    return g,XX,YY,D,B,[D,neg(D),B,neg(B),B[1:]+B[:1],neg(B[1:]+B[:1]),
                         [max(x,y) for x,y in zip(B,B[1:]+B[:1])],
                         [min(x,y) for x,y in zip(B,B[1:]+B[:1])]]
def run(n,c,t,seed=4791,extra=0):
    rng=Random(seed)
    z=Counter()
    for i in range(t):
        r=fixed(n,c,rng,extra,sparse=bool(i%2),nonzero=True)
        A=Atlas(*r)
        g,XX,YY,D,B,V=marg(A)
        for k in (0,1):
            for j,v in enumerate(V):
                if fail(g,v,k):z[k,j]+=1
        if all(fail(g,v,False) for v in V) and not z['both']:
            print('all',n,i,r,D,B,flush=True)
            show(A)
            z['both']+=1
    print(n,c,extra,t,z,flush=True)
if __name__=='__main__':
    run(*map(int,sys.argv[1:]))
