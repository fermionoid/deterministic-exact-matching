"""Symbol repetition in the coefficient recurrence for a rectangular pencil."""
from itertools import combinations
from functools import lru_cache
from random import Random
from collections import Counter

def possible(n,E):
    A=[[] for _ in range(n)]
    for i,j,p in E:A[i].append((j,p))
    @lru_cache(None)
    def match(U):
        i=n-U.bit_count() if hasattr(int,'bit_count') else n-bin(U).count("1")
        if not U:return 1
        w=0
        for j,p in A[i]:
            if U>>j&1:w|=match(U^(1<<j))<<p
        return w
    return [match(((1<<(n+1))-1)^(1<<i)) for i in range(n+1)]

def struct(n,E):
    # Reference path has matching leaving each (j,j) column in turn.
    cols=(n+1)**2
    Q=[[] for _ in range(n*(n+2))]
    for t in range(n+1):
        for i,j,p in E:Q[(t+p)*n+i].append(t*(n+1)+j)
    pivot=[None]*cols
    def alt(i,C):
        for h in Q[i]:
            if h in C:continue
            C.add(h)
            if pivot[h] is None or alt(pivot[h],C):
                pivot[h]=i;return True
        return False
    for i in range(len(Q)):assert alt(i,set())
    u=pivot.index(None)
    R=[[] for _ in range(cols)]
    for v,j in enumerate(pivot):
        if j!=None:
            for k in Q[j]:R[k].append(v)
    S={u};order=[u]
    for v in order:
        for j in R[v]:
            if j not in S:S.add(j);order.append(j)
    return [(c%(n+1),c//(n+1)) for c in order]

def generic(n,E,d,rng,p=101):
    a=n*(n+2)*d
    M=[[0]*(a+d) for _ in range(a)]
    for i,j,h in E:
        for r in range(d):
            for b in range(d):
                x=rng.randrange(p)
                for t in range(n+1):
                    M[((t+h)*n+i)*d+r][(t*(n+1)+j)*d+b]=x
    # kernel basis via Gauss-Jordan
    pv=[];z=0
    for k in range(a+d):
        w=next((i for i in range(z,a) if M[i][k]),None)
        if w is None:continue
        M[z],M[w]=M[w],M[z]
        u=pow(M[z][k],-1,p)
        M[z]=[x*u%p for x in M[z]]
        for i in range(a):
            if i!=z and M[i][k]:
                h=M[i][k]
                M[i]=[(x-h*y)%p for x,y in zip(M[i],M[z])]
        z+=1;pv.append(k)
    if z!=a:return set()
    F=[u for u in range(a+d) if u not in pv]
    G=[[int(i==j) for j in F] for i in range(a+d)]
    for i,j in enumerate(pv):G[j]=[(-M[i][t])%p for t in F]
    def full(G):
        D={}
        for L in G:
            for i,x in enumerate(L):
                if not L[i]:continue
                if i not in D:
                    u=pow(L[i],-1,p);D[i]=[y*u%p for y in L]
                    break
                h=L[i]
                L=[(x-h*y)%p for x,y in zip(L,D[i])]
        return len(D)==d
    return {(i%(n+1),i//(n+1)) for i in range((n+1)**2) if full(G[i*d:i*d+d])}
def run(lim=3):
    rng=Random(993)
    for n in range(1,10):
        P=[(i,i,1) for i in range(n)]+[(i,i+1,0) for i in range(n)]
        rest=[(i,j,c) for i in range(n) for j in range(n+1) for c in range(2)
              if i!=j and i+1!=j]
        z=Counter()
        for a in range(1,lim+1):
            for T in combinations(rest,a):
                E=P+list(T)
                A=possible(n,E)
                bad={(j,t) for j,t in struct(n,E) if not A[j]>>t&1}
                z['graphs']+=1
                if not bad:continue
                z['bad']+=1
                G=generic(n,E,2,rng)
                if G&bad:
                    print('counter',n,T,A,G&bad,flush=True)
                    return
        print(n,z,flush=True)
if __name__=='__main__':run(4)
