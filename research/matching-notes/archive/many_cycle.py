from check_partition import *
from itertools import product
def cycle_list(ns):
    A=[];r=0
    for n in ns:A.append(list(range(r,r+2*n)));r+=2*n
    return A
def cut_filter(M,D):
    N=sum(map(len,D))
    B=[0]*N
    for i,(a,b) in enumerate(M):B[a]=B[b]=1<<i
    for I in D:
        n=len(I)
        if n<4:continue
        for i in range(n):
            Q=0
            for j in range(0,n-1):
                Q^=B[I[(i+j)%n]]
                if j>=1 and j%2 and not Q:return False
                if j>=2 and not j%2 and not Q&(Q-1):return False
    return True
def cycle_filter(M,D):
    N=sum(map(len,D));n=len(M)
    partner=[0]*N
    for a,b in M:partner[a]=b;partner[b]=a
    phase=[0]*N
    for c in range(1<<len(D)):
        for j,I in enumerate(D):
            for i,a in enumerate(I):
                phase[a]=I[(i+(1 if ((c>>j)^i)&1 else -1))%len(I)]
        x=0
        for t in range(n):
            x=phase[partner[x]]
            if x==0 and t<n-1:return False
    return True
def splittable(M,D,groups=False):
    n=len(M);F=(1<<n)-1
    U=[0]*(2*n)
    for i,(a,b) in enumerate(M):U[a]=U[b]=1<<i
    def allowed(s):
        for G in D:
            C=[a%2 for a in G if U[a]&s]
            if C and any(a==b for a,b in zip(C,C[1:]+C[:1])):return False
        return True
    R={0:[]}
    for s in range(1,F):
        if not allowed(s):continue
        if F^s in R:return R[F^s]+[s] if groups else True
        for t in list(R):
            if not t&s:R[t|s]=R[t]+[s]
    return None if groups else False
def sample(ns,sz=0):
    rng=Random(812)
    D=cycle_list(ns);n=sum(ns);ct=Counter();U=set(D[0])
    for M in (pairing(list(range(2*n))) if not sz else (pairs(n,rng) for _ in range(sz))):
        ct['all']+=1
        if not cut_filter(M,D):continue
        ct['no3']+=1
        if not cycle_filter(M,D):continue
        ct['cyc']+=1
        if splittable(M,D):continue
        k=sum((a in U)^(b in U) for a,b in M)
        ct[k]+=1
        if ct[k]==1:print('atom',ns,k,M,flush=True)
    print(ns,ct,flush=True)
if __name__=='__main__':
    for n in range(2,8):
        for a in range(1,n//2+1):
            sample((a,n-a))
    for n in range(8,14):sample((n//2,n-n//2),80000)
