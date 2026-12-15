"""Explore GF2 Schur lifts of a tight block of distinct Sidon-maximal labels."""
from itertools import permutations, product
def dot(a,b):return (a&b).bit_count()&1
def perm(A):
    D={0:1}
    for row in A:
        T={}
        for mask,c in D.items():
            y=row&~mask
            while y:
                a=y&-y;y-=a
                T[a|mask]=T.get(a|mask,0)+c
        D=T
    return sum(D.values())

def search(n,r):
    H=[1<<i|1<<(n-1)for i in range(n-1)]+[(1<<(n-1))-1]
    best=10**9
    for U in product(range(1,1<<r),repeat=n):
        possible={}
        for a in range(1<<r):
            t=sum(dot(x,a)<<i for i,x in enumerate(U))
            possible[t]=a
        if len(possible)!=1<<r or any(x not in possible for x in H):continue
        V=[possible[x]for x in H]
        A=[H[i]|(U[i]<<n)for i in range(n)]+[sum(((a>>j)&1)<<i for i,a in enumerate(V))|(1<<(n+j))for j in range(r)]
        p=perm(A)
        if p<best:best=p;print(n,r,best,'ratio',best/2**n,'Q target',n-1,'U,V',U,V,flush=True)
if __name__=='__main__':
    search(3,2)
    search(4,4)
    search(5,4)

