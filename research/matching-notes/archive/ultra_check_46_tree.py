"""Regression, with no dependency on previous checkers."""
from slot_tree import solve
from random import Random
from fractions import Fraction
from itertools import combinations

def crossing(a,b):
    x,y=sorted(a)
    return (x<b[0]<y)!=(x<b[1]<y)
def tree(D):
    if not D:return False
    cnt=0;g=[{i} for i in range(len(D))]
    for i,j in combinations(range(len(D)),2):
        if not crossing(D[i],D[j]):continue
        if g[i]==g[j]:return False
        for t in g[i]|g[j]:g[t]=g[i]|g[j]
        cnt+=1
    return cnt==len(D)-1
def exc(D):
    R=[]
    for i,j in combinations(range(len(D)),2):
        a,b=D[i];x,y=D[j]
        T=[e for k,e in enumerate(D) if k not in (i,j)]
        if tree(T+[(a,x),(b,y)]) or tree(T+[(a,y),(b,x)]):R.append((i,j))
    return R
def valid(T):
    D=[t[:2] for t in T]
    s=sorted(x for e in D for x in e)
    if len(set(s))!=len(s) or any((x-y)%2==0 for x,y in zip(s,s[1:]+s[:1])):return False
    return tree(D) and not any(T[i][-1]&T[j][-1] for i,j in exc(D))
def brute(L):
    Z={}
    def visit(i,A,S):
        if i==len(L):
            if valid(A):
                w=sum(t[2] for t in A);p=sum(t[3] for t in A)%2
                Z[p]=min(Z.get(p,w),w)
            return
        visit(i+1,A,S)
        if not S.intersection(L[i][:2]):visit(i+1,A+[L[i]],S.union(L[i][:2]))
    visit(0,[],set())
    return Z
def check(n,L):
    Y=solve(n,iter(L));X=brute(L)
    assert {p:t[0] for p,t in Y.items()}==X,(n,L,Y,X)
    for p,(w,T) in Y.items():
        A=[L[i] for i in T]
        assert valid(A) and sum(t[2] for t in A)==w and sum(t[3] for t in A)%2==p
def main():
    print('long',solve(2006,[(0,2003,1,1,0)]))
    assert solve(2006,[(0,2003,1,1,0)])=={1:(1,(0,))}
    L=[(0,1,Fraction(1,8),1,0),(0,1,Fraction(0),1,0)]
    Z=[(a,b,(8*w)*(1<<6)+(1<<(4+i)),t,r) for i,(a,b,w,t,r) in enumerate(L)]
    print('rational',solve(4,L),solve(4,Z))
    assert solve(4,Z)[1]==(32,(1,))
    rng=Random(4601)
    for i in range(400):
        n=[2,4,6,8,10,12,2006,2**100][i%8]
        pool=rng.sample(range(n if n<100000 else 100000),min(n,10))
        if n>=2006:pool=[j+int(j%2==1)*(n-1-max(pool)) for j in pool]
        L=[]
        for j in range(rng.randrange(13)):
            a,b=rng.sample(pool,2)
            L.append((a,b,Fraction(rng.randint(-5,5),rng.randint(1,9)),rng.randrange(2),rng.randrange(8)))
        check(n,L)
    print('400 tests passed')
if __name__=='__main__':main()
