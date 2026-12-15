"""Finite checks for the two scalable cutoff examples. No import of the submission."""
from itertools import combinations
from collections import Counter
from math import prod
from ultra_check_160_search import masks,terms

def instance(W):
    m=len(W)
    assert sorted(W)==list(range(m)) and W[0]==0 and W[-1]==m-1
    word=[None]*(2*m);p=[None]*m
    for i,v in enumerate(W):
        p[v]=W[i-1]
        word[2*v]=W.index(v)-1 if i else m-1
        word[2*v+1]=i
    assert p[0]==m-1 and all(p[i] not in (i-1,i) for i in range(m))
    assert all(a!=b for a,b in zip(word,word[1:]))
    return tuple(word),p

def direct(word,x):
    b=0
    for i,j in enumerate(word):
        if x>>j&1:
            if (i&1)!=b: return False
            b^=1
    return b==0

def signterm(W,z,r):
    m=len(W)
    U=[i for i in range(m)if (z>>i^z>>((i-1)%m))&1]
    sig=(-1)**sum(W[i]>W[j] for i,j in combinations(U,2))
    acc=0
    for S in combinations(U,r):
        acc+=prod((j-i)*(W[j]-W[i]) for i,j in combinations(S,2))*prod(1 if z>>i&1 else -1 for i in S)
    return sig*(-1)**(r//2)*acc

def cycles(p,d):
    m=len(p)
    def visit(start,V):
        for w in (p[V[-1]],p[V[-1]]+1):
            if w==start: yield tuple(V)
            elif start<w<m and w not in V and len(V)<d:yield from visit(start,V+[w])
    for s in range(m):yield from visit(s,[s])

def long_case(b,check_moments=False):
    L=2*b+8
    m=4*b+L
    R=list(range(4*b+1,m-1))+[0,m-1]
    P=sum(([i+1,i+3,i,i+2]for i in range(1,4*b+1,4)),[])+R
    W=[0]+P[-3::-1]+[m-1]
    word,p=instance(W)
    assert all(p[v]==P[(j+1)%m] for j,v in enumerate(P))
    allsmall=sorted(cycles(p,2*b))
    expected=sorted((i+h,i+3) for i in range(1,4*b+1,4) for h in (0,1))
    assert allsmall==expected
    def mask(u):
        deleted={i+h for j,i in enumerate(range(1,4*b+1,4))for h in (3,u>>j&1)}
        return sum(1<<j for j in range(m) if W[(j+1)%m] not in deleted)
    y=mask(0)^(1<<(W.index(R[0])-1))
    sums=[0 for _ in range(0,b+1,2)]
    for u in range(1<<b):
        x=mask(u);z=x^y
        assert x.bit_count()==m-2*b and direct(word,x)
        assert (z^((z<<1)% (1<<m) | (z>>(m-1)))).bit_count()==2+4*u.bit_count()
        assert signterm(W,z,0)==(-1)**(u.bit_count()+1)
        if check_moments:
            for j in range(len(sums)):sums[j]+=signterm(W,z,2*j)
    if check_moments:assert all(v==0 for j,v in enumerate(sums) if 2*j<b)
    print('blocks',b,'m',m,'solutions',1<<b,'sums' if check_moments else 'sign check',sums if check_moments else 'OK')

def padded(m):
    W=[0,2,4,6,3,5,1,7]+list(range(m-2,7,-1))+([m-1] if m>8 else [])
    w,p=instance(W)
    sol=[]
    for D in combinations(range(m),4):
        x=sum(1<<i for i in range(m)if W[(i+1)%m] not in D)
        if direct(w,x):sol.append(x)
    assert sorted(x&255 for x in sol)==[135,204,216,225]
    assert [sum(signterm(W,x,r) for x in sol) for r in (0,2,4)]==[0,0,379296]
    print('pad',m,'OK')

def small(W,f,t,y):
    m=len(W)
    word=[0]*(2*m)
    for i,w in enumerate(W):
        k=2*w+((f>>i)&1)
        word[k]=(i-1)%m;word[k^1]=i
    A=masks(m,word)[t];L=terms(W,f)
    print('small',word,t,y,[(x,L[x^y])for x in A])

if __name__=='__main__':
    for a in [((0,3,2,1),0,1,1),((0,3,2,1,4),0,1,2),((0,2,3,4,1),30,1,8),
              ((0,2,1,3),0,1,2),((0,2,1,4,6,3,5,7),0,2,0),((0,2,4,6,3,5,1,7),0,4,0)]:
        small(*a)
    for m in [8,20,21,28,37]:padded(m)
    for b in [1,2,3,4,5,6,8,10]:long_case(b,b<=6)

