"""Recover compatible circuit transitions and an interlace matrix for two circles."""
from many_cycle import *
from cycle_span import insert,bits,pc

def base(D,M,rot=0):
    # M chords, D cycles alternate X and Z.
    n=len(M)
    mt=[0]*(2*n)
    X=[]
    Z=[0]*(2*n)
    label=[-1]*(2*n)
    setx=[]
    for u,v in M:mt[u]=v;mt[v]=u
    for i,C in enumerate(D):
        t=len(C)
        C=C[1:]+C[:1] if (rot>>i)&1 else C
        setx.append(0)
        for a,b in zip(C[::2],C[1::2]):
            label[a]=label[b]=len(X)
            setx[-1]|=1<<len(X)
            X.append((a,b))
        for a,b in zip(C[1::2],C[2::2]+C[:1]):Z[a]=b;Z[b]=a
    W=[]
    i=0
    while True:
        W.extend((i,Z[i]))
        i=mt[Z[i]]
        if not i:break
    if len(W)<2*n:return None
    T=[label[i] for i in W]
    L=[0]*n
    last=[0]*n
    S=0
    for i in T:
        if S>>i&1:
            L[i]=S^last[i]
            if pc(L[i])%2:L[i]|=1<<i
        S^=1<<i
        last[i]=S
    return (X,setx,L,T,W)

def kernel(L):
    n=len(L)
    B={}
    K=[]
    for i,r in enumerate(L):
        y=1<<i
        while r:
            k=r.bit_length()-1
            if k in B:r^=B[k][0];y^=B[k][1]
            else:B[k]=r,y;break
        if not r:K.append(y)
    return K

def rank(L):return len(L)-len(kernel(L))
def test_diag(L,d):
    U=0
    for x in kernel([v^(d&(1<<i)) for i,v in enumerate(L)]):U|=x
    return U==(1<<len(L))-1

def alternatives(L):
    return [d for d in range(1,1<<len(L)) if test_diag(L,d)]

def is_tree(Q,S):
    from collections import deque
    if sum(pc(Q[i]&S&~(1<<i)) for i in bits(S))!=2*(pc(S)-1):return False
    r=S&-S;U=r
    while r:
        i=(r&-r).bit_length()-1
        r^=1<<i
        T=Q[i]&S&~U
        r|=T;U|=T
    return U==S

def good(M,D,rot=0):
    t=base(D,M,rot)
    if not t:return False
    X,P,L,T,W=t
    return all(is_tree(L,p) for p in P)

def inspect(M,D,rot=0):
    X,P,L,T,W=base(D,M,rot)
    n=len(M)
    assert all(all((L[i]>>j&1)==(L[j]>>i&1) for j in range(n)) for i in range(n))
    for C in P:
        assert all(pc(C&e)%2==0 for e in L)
    assert len(kernel(L))==len(D)
    if len(D)==2:
        A=set(D[0])
        r=sum((u in A)^(v in A) for u,v in M)
        R=rank([L[i]&P[1] for i in bits(P[0])])
        assert r==2+2*R
    U=alternatives(L)
    if not U:assert good(M,D,rot)
    return U

if __name__=="__main__":
    tally=Counter()
    for n in range(3,8):
        for a in range(1,n//2+1):
            D=cycle_list([a,n-a])
            for M in pairing(list(range(2*n))):
                if not cycle_filter(M,D):continue
                tally['all Hamiltonian']+=1
                U=inspect(M,D)
                if U:
                    assert splittable(M,D),(M,D,U)
                    tally['another']+=1
                else:
                    x=splittable(M,D)
                    tally['no diag, split' if x else 'atom']+=1
                    if x and tally['no diag, split']==1:print('strict',n,a,M,splittable(M,D,True))
        print(n,tally,flush=True)
