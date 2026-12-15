"""Build the time-invariant systems in balanced_index.md.

Entries use signed symbolic indices: zero absent, +/-1 constant,
and for |i|>=2 the parameter t_|i| with the indicated sign.
A[(row,col)] maps column states to row states, B[(row,col)] maps inputs.
"""
from dataclasses import dataclass
from itertools import count

@dataclass
class System:
    n:int
    b:int
    T:int
    characteristic:int
    A:dict
    B:dict

def system(D,F,G,r,mode):
    """D,F,G are already a perfect 1-factorization on 0,...,2K-1.
    'bip' uses the sides defined by D+F, 'three' and 'binary' allow twists.
    """
    D,F,G=map(tuple,(D,F,G))
    K=len(D)
    assert 1<=r<K and K==len(F)==len(G)
    counter=count(2)
    A={};B={}
    def put(M,i,j,x):
        assert (i,j) not in M and x
        M[i,j]=x
    mate={}
    for i,j in D:mate[i]=j;mate[j]=i
    if mode=='bip':
        ff={}
        for i,j in F:ff[i]=j;ff[j]=i
        i=D[0][0]
        left={};right={}
        for t in range(K):
            left[i]=t
            right[mate[i]]=t
            i=ff[mate[i]]
        assert len(left)==len(right)==K and i==D[0][0] and not (left.keys()&right.keys())
        for a,b in F+G:
            if a not in left:a,b=b,a
            if a not in left or b not in right:raise ValueError('not bipartite')
            put(A,right[b],left[a],next(counter))
        h,d,k,u,b=K,K,r,0,2
    elif mode in ('three','binary'):
        for i,j in F+G:
            i,j=sorted((i,j))
            x=next(counter)
            # (D^-1)_(mate(i),i) is +1 if mate(i)>i, -1 otherwise.
            put(A,mate[i],j,x if mate[i]>i else -x)
            put(A,mate[j],i,-x if mate[j]>j else x)
        a,c=sorted(D[0])
        h=2*K
        if mode=='binary':
            put(A,a,c,1)
            d,k,u,b=2*K,2*r,c,2
        else:
            d,k,u,b=K,r,a,3
            put(B,c,2,1)
            put(B,h+K+2,2,1)
    else:raise ValueError(mode)
    T=d+1
    for i in range(T):put(A,h+i+1,h+i,next(counter))
    put(B,u,0,next(counter))
    put(B,h+k+1,0,next(counter))
    put(B,h,1,next(counter))
    assert h+T+1+(b==3)==b*T
    return System(b*T,b,T,2 if mode=='binary' else 0,A,B)
