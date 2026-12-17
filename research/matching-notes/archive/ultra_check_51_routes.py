"""Unlabelled routing necessary conditions for a six-cycle, even with parallel edges."""
from itertools import product,permutations
from collections import Counter
def a(i):return (i%3)*2
def b(i):return ((i+1)%3)*2+1
def generate(i,k,first=False):
    for t in range(k+1):
        for perm in ([tuple(range(t))] if first else permutations(range(k),t)):
            for mask in (range(1) if first else range(1<<t)):
                W=[(6+2*x)^((mask>>j)&1) for j,x in enumerate(perm)]
                for l in range(t+1):
                    def path(u,v,y):
                        return tuple(zip([u]+[x^1 for x in y],y+[v]))
                    A=path(a(i+1),a(i+2),W[:l])
                    B=path(b(i+1),b(i+2),W[l:])
                    def addF(R):
                        d=[-1]*(6+2*k)
                        for x,y in R:d[x],d[y]=y,x
                        for x in range(6,6+2*k):
                            if d[x]<0:d[x]=x^1
                        return tuple(d)
                    yield (addF(A),addF(B),addF(A+B),tuple(W),l)
def link(R,T,x):
    if R[x]<0:R,T=T,R
    while R[x]>=0:x=R[x];R,T=T,R
    return x
def test(i,j,R,T,same):
    # all three endpoint comparisons include the full complement F.
    if link(R[2],T[2],a(i))!=b(j):return False
    if (j-i)%3!=(2 if same else 1):i,j,R,T=j,i,T,R
    k=3-i-j
    # The alternating path pairs endpoints kept apart after the exchange.
    return link(R[0],T[1],a(k))==b(i) if same else link(R[0],T[1],a(k))==b(k)
