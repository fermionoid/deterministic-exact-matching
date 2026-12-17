"""Check the sharp budget, integer lattice and primal/dual boundaries on Petersen."""
from itertools import combinations,product
from fractions import Fraction as F
E=[(i,(i+1)%5) for i in range(5)]+[(5+i,5+(i+2)%5) for i in range(5)]+[(i,i+5) for i in range(5)]
S=[frozenset(M) for M in combinations(range(15),5) if len(set().union(*(set(E[j]) for j in M)))==10]
A=[tuple(int(i in M) for i in range(15)) for M in S]
def rank(rows,p=0):
    d={}
    for row in rows:
        v=list(row) if p else list(map(F,row))
        for j in range(len(row)):
            if not v[j]:continue
            if j not in d:
                d[j]=[(x*pow(v[j],-1,p))%p if p else x/v[j] for x in v]
                break
            v=[(x-v[j]*y)%p if p else x-v[j]*y for x,y in zip(v,d[j])]
    return len(d)
def add(*rows):return tuple(map(sum,zip(*rows)))
def sub(x,y):return tuple(a-b for a,b in zip(x,y))
def tag(v):return sum(v[:5])%2
def tau(v):return sum(v[10:])//2%2
def price(v,r):return F(sum(v[10:])-r,2)
def main():
    b=(1,)*15
    assert len(S)==6 and add(*A)==add(b,b)
    assert all(len(x&y)==1 for x,y in combinations(S,2))
    assert all(not tag(a) for a in A) and tag(b)==1
    assert price(b,3)==1 and [price(a,1) for a in A]==[0]*5+[2]
    C=[a for a in A if price(a,1)<=price(b,3)]
    for p in (0,2,3,5):
        rr=(rank(C,p),rank(A,p))
        assert rr==((5,5) if p==2 else (5,6))
        print('field',p or 'Q','ranks cheap/all',rr)
    assert [sum(a[10:]) for a in A]==[1]*5+[5]
    assert all(tau(sub(a,A[0]))==0 for a in A)
    d=sub(b,add(A[0],A[0],A[0]))
    assert tag(d)==tau(d)==1
    assert add(d,d)==add(*(sub(a,A[0]) for a in A))
    # Direct sum of two copies, projected slots are individually observable.
    z=(0,)*15
    marks={(tau(v),tau(w)) for v,w in product([z,d],repeat=2)}
    assert len(marks)==4
    # Over binary edge labels, all attainable row words have even weight.
    words={tuple((sum(M[j] for j in range(15) if t>>j&1)%2) for M in A) for t in range(1<<15)}
    assert len(words)==32 and min(map(sum,words-{(0,)*6}))==2
    assert all(sum(w)%2==0 for w in words)
    # No M can be removed: the unique six weights are all halves.
    for M in A:
        W=sub(b,M)
        assert not any(all(x<=y for x,y in zip(R,W)) for R in A)
    # Alternate price / tag: one fixed spoke has cost and label 1.
    assert sum(R[10] for R in A)==2
    odd=next(R for R in A if R[10])
    assert add(b,odd)[10]==2
    print('nonzero labels on rows',len(words)-1,'minimum mass',F(2,2),
          'single removable PM count',0,'two-copy residue patterns',sorted(marks))
if __name__=='__main__':main()
