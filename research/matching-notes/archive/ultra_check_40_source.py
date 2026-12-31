"""Rank-one pure examples with V=P4, and a source obstruction test by marked tree diagrams."""
from itertools import combinations
from functools import lru_cache
from ultra_check_40_tools import *

def canonical(L,S):
    def rooted(i,prev):
        return ('+' if S>>i&1 else '-')+'('+''.join(sorted(rooted(j,i) for j in bits(L[i]) if j!=i and j!=prev))+')'
    return min(rooted(i,-1) for i in range(len(L)))

def norm(W):
    def name(R):
        labels={}
        return tuple(labels.setdefault(x,len(labels)) for x in R)
    return min(name(Q[i:]+Q[:i]) for Q in (W,W[::-1]) for i in range(len(Q)))

@lru_cache(None)
def diagrams(n):
    if n==1:return {(0,0)}
    return {norm(W[:i]+(n-1,W[i],n-1)+W[i+1:]) for W in diagrams(n-1) for i in range(len(W))}

def analyze(n):
    trees={};circles=set()
    for W in diagrams(n):
        Q=[]
        for i in range(n):
            l=W.index(i);r=W.index(i,l+1)
            v=0
            for j in W[l+1:r]:v^=1<<j
            Q.append(v^((v.bit_count()%2)<<i))
        Q=tuple(Q);trees[canonical(Q,0)]=Q
        for i in range(2*n):
            S=0
            for j in range(i,i+2*n-1,2):
                S^=(1<<W[j%(2*n)])^(1<<W[(j+1)%(2*n)])
                if not S:continue
                c=canonical(Q,S);circles.add(c)
    allm={}
    for Q in trees.values():
        for S in range(1,1<<n):
            if S.bit_count()%2==0:allm[canonical(Q,S)]=(Q,S)
    print(n,len(trees),len(allm),len(circles),flush=True)
    if set(allm)-circles:
        F=next(iter(sorted(set(allm)-circles)))
        Q,S=allm[F]
        edges=[(i,j) for i in range(n) for j in bits(Q[i]) if i<j]
        J=lap(n+4,edges+[(n+i,n+i+1) for i in range(3)]+list(product(bits(S),range(n,n+4))))
        print('noncircle',F,edges,list(bits(S)),J,kernel(J),other(J),flush=True)
        return True
if __name__=='__main__':
    for n in range(2,9):
        if analyze(n):break
