"""Exact coefficient and brace check, pure Python, no floating point arithmetic."""
from itertools import product
from functools import lru_cache
from math import prod

def graph(d=(1,1,2,2)):
    n=3*len(d)
    E={}
    for h,price in enumerate(d):
        for i,j in product(range(3),repeat=2):
            if (i,j)!=(1,0):
                red=((i,j)==(1,1)) or (price==2 and i!=1 and j==2)
                E[3*h+i,3*h+j]=int(red)
            E[3*h+i,(3*h+3+j)%n]=1
    return n,E

def hall(n,E):
    joint=[sum(1<<j for j in range(n) if (i,j) in E) for i in range(n)]
    cnt=0
    for b in range(1,1<<n):
        y=0
        for i in range(n):
            if b>>i&1:y|=joint[i]
        a=bin(b).count("1")
        assert bin(y).count("1")>=min(n,a+2)
        cnt+=1
    return cnt

def match(n,E,t):
    adj=[[j for j in range(n) if (i,j) in E] for i in range(n)]
    def visit(i,avail,target):
        if target<0 or target>n-i:return
        if i==n:
            if not target:yield ()
            return
        for j in adj[i]:
            if avail>>j&1:
                for p in visit(i+1,avail^(1<<j),target-E[i,j]):yield (j,)+p
    return list(visit(0,(1<<n)-1,t))

def signed(L,A=None):
    n=len(L[0])
    out=[0]*(n*(n-1)//2+1)
    for p in L:
        q=[(-1)**sum(i>j for r,i in enumerate(p) for j in p[r+1:])]
        for i,j in enumerate(p):
            a=i if A is None else A[i]
            for _ in range(j):
                q=[a*x+y for x,y in zip(q+[0],[0]+q)]
        for i,x in enumerate(q):out[i]+=x
    return out

def det_series(n,E,t,s):
    @lru_cache(None)
    def rows(U):
        if not U:return [1]+[0]*t
        i=n-bin(U).count("1")
        z=[0]*(t+1)
        sign=1
        for j in range(n):
            if not U>>j&1:continue
            if (i,j) in E:
                w=E[i,j]
                old=rows(U^(1<<j))
                c=sign*(s+i)**j
                for a in range(t-w+1):z[a+w]+=c*old[a]
            sign=-sign
        return z
    z=rows((1<<n)-1)
    rows.cache_clear()
    return z

def total(n,E):
    @lru_cache(None)
    def rec(U):
        if not U:return 1
        i=n-bin(U).count('1')
        return sum(rec(U^(1<<j)) for j in range(n) if U>>j&1 and (i,j) in E)
    return rec((1<<n)-1)

if __name__=="__main__":
    n,E=graph()
    L=match(n,E,2)
    poly=signed(L)
    print(n,len(E),hall(n,E),total(n,E),len(L),L[0])
    assert len(L)==48 and poly==[0]*67
    print("all zero coefficients",len(poly))
    for s in range(1,68):
        assert det_series(n,E,2,s)[2]==0
    print("det evaluations",67)
    for A in ([j*j for j in range(n)],[2**j for j in range(n)], [1,0]+list(range(2,n))):
        Q=signed(L,A)
        print("variation",max((j for j,a in enumerate(Q) if a),default=-1),sum(Q))
        assert any(Q)
