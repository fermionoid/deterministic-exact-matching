"""Look for a gap between a matching determinant's order and its corank.
No third-party packages or project code."""
from itertools import combinations,permutations
from random import Random
from collections import Counter
from fractions import Fraction

def all_pm(A):
    def gen(x,left,inv):
        i=len(x)
        if i==len(A):
            yield x,1-2*(inv&1)
        else:
            for j in A[i]:
                if j in left:
                    yield from gen(x+(j,),left-{j},inv+sum(k>j for k in x))
    return list(gen((),set(range(len(A))),0))
def corank(A):
    B=[[Fraction(j in a)for j in range(len(A))]for a in A]
    r=0
    for c in range(len(A)):
        for i in range(r,len(A)):
            if B[i][c]:
                B[r],B[i]=B[i],B[r]
                for j in range(r+1,len(A)):
                    if B[j][c]:
                        t=B[j][c]/B[r][c]
                        B[j]=[a-t*b for a,b in zip(B[j],B[r])]
                r+=1;break
    return len(A)-r
def order(A,P):
    for j in range(len(A)+1):
        counts=Counter()
        for p,s in P:
            for pins in combinations(enumerate(p),j):counts[pins]+=s
        if any(counts.values()):return j,next((a,b)for a,b in counts.items()if b)
def sample(n,rng):
    A=[{i} for i in range(n)]
    for _ in range(2):
        p=list(range(n))
        while True:
            rng.shuffle(p)
            if all(p[i]not in A[i]for i in range(n)):break
        for i,j in enumerate(p):A[i].add(j)
    return A
def check(A):
    P=all_pm(A)
    if sum(v for p,v in P):return
    if any(sum(v for p,v in P if p[i]==j)for i,a in enumerate(A)for j in a):return
    n=len(A)
    visiting={0}
    for _ in A:visiting=set.union(*(A[i]for i in visiting))
    if len(visiting)<n:return
    j,h=order(A,P)
    r=corank(A)
    if j>r:print('n',n,'A',A,'PM',len(P),'corank',r,'order',j,h,flush=True);return True
def search():
    rng=Random(162)
    for n in range(4,12):
        for _ in range(3000):
            if check(sample(n,rng)):return
        print('sample',n,flush=True)

if __name__=='__main__':search()

