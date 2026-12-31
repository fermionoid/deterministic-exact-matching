"""Near the +2 shift, search P1F examples by the three-line permanent definition."""
import itertools as it
from math import comb


def single(Q):
    i=0
    seen=set()
    while i not in seen:
        seen.add(i)
        i=Q[i]
    return len(seen)==len(Q) and i==0


def check(Q):
    n=len(Q)
    return single(Q) and single([(v-1)%n for v in Q])


def family(n,h,k=4):
    support=sorted(set(range(k)) | {n-2,n-1})
    if h-2 not in support:
        return
    J=[x for x in support if x!=n-1]
    init=[(i+2)%n for i in range(n)]
    init[n-1]=h
    A=set([(i+2)%n for i in support])-{h}
    for tup in it.permutations(sorted(A)):
        if any(i==v or v==i+1 for i,v in zip(J,tup)):
            continue
        Q=init.copy()
        for i,v in zip(J,tup):
            Q[i]=v
        if check(Q):
            yield Q


def score(Q,h):
    n=len(Q)
    assert check(Q)
    assert Q[-1]==h
    sig=list(range(h))+list(range(h+1,n))+[h]
    # subset DP over permutation images with exactly h fixed points
    a={(0,0):1}
    for i in range(n):
        b={}
        for (mask,r),v in a.items():
            for j in (i,(i+1)%n,Q[i]):
                if mask>>j&1:
                    continue
                s=r+(j==i)
                if s>h or s+n-i-1<h:
                    continue
                key=(mask | 1<<j,s)
                b[key]=b.get(key,0)+v*(-1 if (mask>>j).bit_count()&1 else 1)*(2 if sig[i]==j else -1)
        a=b
    return a[(2**n-1,h)]*(-1)**(n-h-1)


def resize(q,n):
    m=len(q)
    return [(q[i] if i<m-2 else i+2) for i in range(n-2)]+q[-2:]


if __name__=='__main__':
    for k in (4,5,6,7):
        for h in range(2,k+2):
            n=k+10+(1-k%2)
            cases=[]
            for Q in family(n,h,k):
                vals=[score(resize(Q,l),h) for l in (n,n+4,n+50)]
                if min(vals)<=0:
                    cases.append((vals,Q))
            print(n,k,h,len(cases),min(cases,default=None),next((q for v,q in cases if 0 in v),None),flush=True)

