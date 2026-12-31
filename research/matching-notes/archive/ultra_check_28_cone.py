"""Try to separate all signs in the finite n=6 coefficient array.
Numerics only propose a test. Check any positive certificate by integer arithmetic.
"""
from itertools import permutations,combinations
import numpy as np

def array(n):
    s=n*(n-1)//2
    d=sum(i*i for i in range(n))+1
    X=[]
    for p in permutations(range(n)):
        a=np.zeros((s+1,d),dtype=np.int64)
        a[0,0]=(-1)**sum(u>v for u,v in combinations(p,2))
        for i,k in enumerate(p):
            for _ in range(k):
                b=np.zeros_like(a)
                b[1:]+=a[:-1]
                b[:,i:]+=a[:,:d-i]
                a=b
        X.append(a.flatten())
    X=np.asarray(X).T
    return X[np.any(X!=0,axis=1)]


def test(n):
    X=array(n)
    U,s,V=np.linalg.svd(X.astype(float),full_matrices=False)
    r=np.count_nonzero(s>1e-8)
    print('shape, numerical rank, cutoff',X.shape,r,s[r-1:r+1],flush=True)
    V=V[:r]
    x=np.ones(len(V.T))
    for j in range(6000):
        y=V.T@(V@x)
        if j in [0,50,500,2000,5999]:print(j,y.min(),y.max(),np.linalg.norm(x-y),flush=True)
        if y.min()>1e-5:
            l=(U[:,:r]@((V@x)/s[:r]))/y.min()
            scale=2**20
            a=[round(t*scale) for t in l]
            z=[sum(v*int(w) for v,w in zip(a,c)) for c in X.T]
            print('exact integer minimum and maximum',min(z),max(z),flush=True)
            if min(z)>0:
                print(a)
                return
        x=np.maximum(y,1)
    print('no separation obtained',flush=True)

if __name__=='__main__':test(6)
