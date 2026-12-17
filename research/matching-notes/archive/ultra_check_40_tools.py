"""Bit operations for the independent matrix review. Kernels are solved by column elimination."""
from itertools import combinations,product,permutations
from collections import Counter
from functools import lru_cache

def bits(x):
    while x:
        j=x&-x
        yield j.bit_length()-1
        x^=j

def rank(rows):
    basis={}
    for x in rows:
        while x:
            h=x.bit_length()
            if h in basis:x^=basis[h]
            else:basis[h]=x;break
    return len(basis)

def null(rows,n):
    a=list(rows)
    p=[]
    for j in range(n):
        k=len(p)
        u=next((i for i in range(k,len(a)) if a[i]>>j&1),None)
        if u is None:continue
        a[k],a[u]=a[u],a[k]
        for i in range(len(a)):
            if i!=k and a[i]>>j&1:a[i]^=a[k]
        p.append(j)
    return [sum(1<<i for i,r in zip(p,a) if r>>j&1)|(1<<j) for j in range(n) if j not in p]

def kernel(L,d=0):
    return null([r^((1<<i)&d) for i,r in enumerate(L)],len(L))
def full(L,d):
    covered=0
    for v in kernel(L,d):covered|=v
    return covered==(1<<len(L))-1
def other(L):
    return next((d for d in range(1,1<<len(L)) if full(L,d)),None)

def lap(n,E):
    R=[0]*n
    for i,j in E:
        x=(1<<i)|(1<<j);R[i]^=x;R[j]^=x
    return tuple(R)
def offsets(L,A):
    x=0
    for i in bits(A):x^=L[i]
    return x
def color3(L,U=0):
    # S=first bit 1, other bit is 1 everywhere outside S.
    N=(1<<len(L))-1
    for S in range(1,N):
        if S in (U,N^U):continue
        z=offsets(L,S)
        if z&~S:continue
        R=[(L[i]&S)^((1<<i)&z) for i in bits(S)]
        if rank(R)==rank([r|((z>>i&1)<<len(L)) for i,r in zip(bits(S),R)]):return S
    return None
def graph(n,edge_mask):
    return lap(n,(e for i,e in enumerate(combinations(range(n),2)) if edge_mask>>i&1))
if __name__=='__main__':
    for n in range(3,7):
        count=Counter()
        for a in range(1<<(n*(n-1)//2)):
            if a.bit_count()<=n-1:continue
            L=graph(n,a)
            if rank(L)!=n-1:continue
            count['connected odd tree count with cycle']+=1
            if color3(L) is None:
                count['no 3']+=1
                if not other(L):
                    print('fails',n,L);break
        print(n,count,flush=True)
