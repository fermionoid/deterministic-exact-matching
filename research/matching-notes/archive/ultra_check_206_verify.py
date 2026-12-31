"""Round 206 certificate checker. Directly exchange successors on 2*m positions."""
from collections import defaultdict, Counter
from itertools import combinations
from math import comb

def cycles(succ):
    n=len(succ)
    assert sorted(succ)==list(range(n))
    unseen=set(range(n))
    while unseen:
        x=min(unseen)
        walk=[]
        while x in unseen:
            walk.append(x)
            unseen.remove(x)
            x=succ[x]
        assert x==walk[0]
        yield walk

def check_tours(p):
    m=len(p)
    assert list(sorted(p))==list(range(m))
    for d in (0,1):
        assert len(list(cycles([(i+d)%m for i in p])))==1

def compute(p,k,details=False):
    check_tours(p)
    m=len(p)
    coeff=[0]*(2*k+1)
    good=[]; table=Counter()
    for S in combinations(range(m),k):
        succ=list(range(1,2*m))+[0]
        ends=set()
        for i in S:
            a,b=2*i,2*p[i]+1
            ends.update([a,b])
            succ[a],succ[b]=succ[b],succ[a]
        E=sorted(ends)
        alternating=all((u-v)%2 for u,v in zip(E,E[1:]+E[:1]))
        sig=tuple(sorted(sum((1 if i%2==0 else -1) for i in C if i in ends) for C in cycles(succ)))
        assert len(sig)%2==(k+1)%2 and sum(sig)==0
        assert (sum(abs(j) for j in sig)==2*k)==alternating
        table[sig]+=1
        if alternating: good.append((S,sig))
        g={0:1}
        for d in sig:
            h=defaultdict(int)
            for j,c in g.items():
                h[j]+=c
                h[j+d]-=c
            g=h
        for j,c in g.items(): coeff[k+j]+=c
    assert sum(table.values())==comb(m,k)
    if details:
        print('p',p,'k',k,'successes',len(good),'first',good[:2])
        print('signatures without 0:', sorted((s,c) for s,c in table.items() if 0 not in s))
        print('zero products',sum(c for s,c in table.items() if 0 in s))
        print('coeff -k..k',coeff)
        print('Taylor at one, shifted by y^k:', [sum(c*comb(i,j) for i,c in enumerate(coeff)) for j in range(len(coeff))])
    return good,coeff

def family(m):
    assert m>=5 and m%2
    alpha=list(range(m))
    for i,j in [(0,m-3),(m-4,m-2)]:
        alpha[i],alpha[j]=j,i
    p=[None]*m
    for i,j in enumerate(alpha):
        a,b=sorted((i,m+j),key=lambda t:t%2)
        assert a%2==0 and b%2==1
        p[a//2]=b//2
    return p,[(i+(m-1)//2)%m for i in range(m)]

if __name__=='__main__':
    for k,Y,N,result in [
            (2,*family(5), [0]*5),
            (6,[1,4,3,0,5,8,7,2,6],[1,2,3,7,5,0,4,8,6],[0,0,9,0,-9,-18,0,18,9,0,-9,0,0]),
            (3,[1,3,6,8,9,10,0,2,4,5,7],[3,4,5,6,7,8,9,10,0,1,2],[0,-66,-99,330,-99,-66,0])]:
        good,cf=compute(Y,k,True)
        no,cf2=compute(N,k,True)
        assert good and not no and cf==cf2==result
    for m in range(5,18,2):
        Y,N=family(m)
        for k in range(2,m-2,2):
            good,a=compute(Y,k)
            bad,b=compute(N,k)
            assert good and not bad and a==b==[0]*(2*k+1)
    print('Even-k pairs verified through m=17.')
