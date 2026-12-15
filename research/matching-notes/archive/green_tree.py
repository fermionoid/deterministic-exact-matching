from two_circle_matrix import *
from itertools import product
from collections import Counter

def inv(A):
    n=len(A)
    H=[r|(1<<(i+n)) for i,r in enumerate(A)]
    for i in range(n):
        pivot=next((j for j in range(i,n) if H[j]>>i&1),None)
        if pivot is None:return None
        H[i],H[pivot]=H[pivot],H[i]
        for k in range(n):
            if i!=k and H[k]>>i&1:H[k]^=H[i]
    return [r>>n for r in H]

def green(L,a):
    n=len(L);b=n-a
    I=list(range(1,a))+list(range(a+1,n))
    def shrink(r):return sum(((r>>i)&1)<<j for j,i in enumerate(I))
    def expand(r):return sum(1<<I[j] for j in bits(r))
    W=inv([shrink(L[j]) for j in I])
    if W is None:return
    H=[0]*n
    for j,i in enumerate(I):H[i]=expand(W[j])
    def tree_s(t,u):
        J=range(t,t+u)
        K=inv([(H[j]>>(t+1))&((1<<(u-1))-1) for j in range(t+1,t+u)])
        if not K:return
        E=[]
        for i,l in enumerate(K):
            if pc(l)%2:E.append((t,t+i+1))
            for j in bits(l&((1<<i)-1)):E.append((t+j+1,t+i+1))
        if len(E)==u-1:return E
    E=tree_s(0,a);F=tree_s(a,b)
    if not E or not F:return
    R=[sum((pc((H[i]^H[j])&((1<<u)|(1<<v)))%2)<<d for d,(u,v) in enumerate(F)) for i,j in E]
    return E,F,R,H

def from_green(E,F,R):
    a=len(E)+1;b=len(F)+1
    n=a+b
    k=a-1;l=b-1
    H=[(1<<i)|(w<<k) for i,w in enumerate(R)]
    H+=[(1<<(j+k))|sum(((w>>j)&1)<<i for i,w in enumerate(R)) for j in range(l)]
    I=inv(H)
    if I is None:return
    L=[0]*n
    S=E+F
    for u,(i,j) in enumerate(S):
        for v in bits(I[u]):
            s,t=S[v]
            z=(1<<s)|(1<<t)
            L[i]^=z;L[j]^=z
    return L

def view(L,a):
    Q=green(L,a)
    if Q is None:return
    E,F,R,H=Q
    assert from_green(E,F,R)==L
    print('E',E,'F',F)
    for r in R:print("".join('1' if r>>j&1 else '-' for j in range(len(F))))
    print('d',[list(bits(v)) for v in alternatives(L)])

def is_tree_blocks(L,a):
    p=(1<<a)-1
    return is_tree(L,p) and is_tree(L,(1<<len(L))-1-p)

def rt(a,t,rng):
    return [(t+i,t+rng.randrange(i)) for i in range(1,a)]
def sample_green(a,b,rng,dense=.5):
    E,F=rt(a,0,rng),rt(b,a,rng)
    R=[sum(1<<j for j in range(b-1) if rng.random()<dense) for _ in E]
    return E,F,R

def ferrers(R):
    return all((u&v) in (u,v) for u in R for v in R)

if __name__=="__main__":
    for L,a in [([27,45,54,51,29,46],3),([58,245,54,249,255,63,90,154],4),([54,51,57,60,63,63],4)]:
        view(L,a)
    rng=Random(1317)
    ct=Counter()
    for _ in range(20000):
        a,b=[rng.randrange(3,8) for _ in range(2)]
        E,F,R=sample_green(a,b,rng)
        k=rank(R)
        if k<2:continue
        L=from_green(E,F,R)
        if not L or not is_tree_blocks(L,a):continue
        ct[k,ferrers(R)]+=1
        if ferrers(R) and ct[k,True]==1:view(L,a)
    print(ct)
