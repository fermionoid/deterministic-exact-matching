from random import Random
from itertools import combinations
from collections import Counter
def pc(x):return bin(x).count('1')
def bits(x):
    while x:
        y=x&-x
        yield y.bit_length()-1
        x^=y
def pairs(n,rng):
    p=list(range(2*n))
    rng.shuffle(p)
    return list(zip(p[::2],p[1::2]))
def circle(n):
    return [(i,(i+1)%(2*n)) for i in range(2*n)]
def dualcuts(M):
    n=len(M); E=M+circle(n); F=(1<<n)-1
    inc=[0]*(2*n)
    for i,(u,v) in enumerate(E):
        inc[u]|=1<<i;inc[v]|=1<<i
    tight=[]
    for i in range(2*n):
        C=0
        for d in range(n):
            C^=inc[(i+d)%(2*n)]
            if d>0 and not d%2:
                if pc(C&F)==1:return
                if (C>>n)&((C&F)<<n):pass
                tight.append(C)
    return list(set(tight))
def PM(M):
    n=len(M)
    E=M+circle(n)
    inc=[[] for _ in range(2*n)]
    for i,(a,b) in enumerate(E):
        inc[a].append((b,i));inc[b].append((a,i))
    def rec(todo,s):
        if not todo:
            yield s;return
        j=(todo&-todo).bit_length()-1
        for v,i in inc[j]:
            if (todo>>v)&1:
                yield from rec(todo^(1<<v)^(1<<j),s|(1<<i))
    yield from rec((1<<(2*n))-1,0)
def insert(B,z):
    while z:
        j=z.bit_length()-1
        if j in B:z^=B[j]
        else:B[j]=z;return True
    return False
def check(M):
    n=len(M);F=(1<<n)-1;K=dualcuts(M)
    if K is None:return
    safe=[];bad=[];B={}
    for P in PM(M):
        if (P&F)==F:continue
        if any(P&C==C for C in K):bad.append(P&F)
        else:insert(B,P&F);safe.append(P&F)
    key=(n-len(B),bool(bad))
    if insert(B,F):return key,False,(M,safe,bad)
    return key,True,None
def sample(seed=1783):
    rng=Random(seed)
    for n in range(3,14):
        ct=Counter()
        for i in range(8000):
            M=pairs(n,rng);r=check(M)
            if r is None:continue
            key,ok,L=r
            if not ok:
                print(n,L,flush=True);return
            ct[key]+=1
        print(n,ct,flush=True)
if __name__=='__main__':sample()
