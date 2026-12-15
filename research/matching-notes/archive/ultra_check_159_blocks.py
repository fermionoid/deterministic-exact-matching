"""One backward jump per block, opened up in the all-local sector."""
from itertools import permutations, combinations
from collections import Counter
def cycles(n):
    for tail in permutations(range(1,n)):
        Q=(0,)+tail
        P=[None]*n
        for i,j in zip(Q,Q[1:]+Q[:1]):P[i]=j
        if P[0]==n-1 or any(i==j+1 for i,j in enumerate(P)):continue
        yield tuple(P)
def local(P,cross):
    n=len(P);r=P.index(n-1)
    # when crossing, force P(r)=n-1. No-cross forces r if used to move to 0.
    L=[]
    for t in range(n+1):
        for X in combinations(range(n),t):
            if cross and r in X:continue
            W=sorted(j for j in range(n-1) if P.index(j) not in X)
            D=[i for i in range(n) if i not in X]
            if not cross and r in D:W=[-1]+W
            if cross:W.append(n-1)
            if all(i-w in (0,1)for i,w in zip(D,W)):
                H={j:i for i,j in zip(D,W)}
                f={i:H[P[i] if cross or i!=r else -1] for i in D}
                Y=set(D);c=0
                while Y:
                    i=next(iter(Y));c+=1
                    while i in Y:Y.remove(i);i=f[i]
                L.append((tuple(D),sum(D)-sum(W),c))
    return L
def good(P):
    Z=local(P,False)
    for d in sorted({len(D)for D,c,h in Z}):
        W=[(D,c,h) for D,c,h in Z if len(D)==d]
        lo=min(c for D,c,h in W)
        B=[(D,c,h)for D,c,h in W if c==lo]
        if sum((-1)**h for D,c,h in B):continue
        if max(((lo-c)/(d-len(D))for D,c,h in Z if len(D)<d),default=0)<min(((c-lo)/(len(D)-d)for D,c,h in Z if len(D)>d),default=100):
            return d,lo,B,Z
if __name__=='__main__':
    for n in range(4,11):
        for P in cycles(n):
            Y=good(P)
            if Y:
                print(P,Y)
                raise SystemExit()
        print(n,'none',flush=True)
