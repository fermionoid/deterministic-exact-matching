from itertools import permutations
from collections import Counter, defaultdict
from random import Random

def inv(perm):
    P=[0]*len(perm)
    for i,x in enumerate(perm):P[x]=i
    return P

def distances(A,B,C):
    m=len(A)
    I=inv(A); idx=[-1]*m
    x=0
    for t in range(m):
        if idx[x]!=-1:return None
        idx[x]=t
        x=I[B[x]]
    return [(idx[I[C[i]]]-idx[i])%m for i in range(m)]

def test(P):
    m=len(P)
    F=[list(range(m)),[(x+1)%m for x in range(m)],P]
    cyc=[(1,2,0),(2,0,1),(0,1,2)]
    dis=[distances(F[a],F[b],F[c]) for a,b,c in cyc]
    if None in dis:return
    S=defaultdict(Counter);num=Counter()
    def rec(i,cols,sgn,cnt,ds):
        if i==m:
            if min(cnt)>0:
                w=tuple((ds[j]+cnt[cyc[j][1]])//m for j in range(3))
                S[tuple(cnt)][w]+=sgn;num[tuple(cnt)]+=1
            return
        for j in range(3):
            k=F[j][i]
            if cols>>k&1:continue
            cnt[j]+=1;ds[j]+=dis[j][i]
            rec(i+1,cols|(1<<k),-sgn if (cols>>k).bit_count()&1 else sgn,cnt,ds)
            cnt[j]-=1;ds[j]-=dis[j][i]
    rec(0,0,1,[0]*3,[0]*3)
    for cnt,G in S.items():
        if not any(G.values()):
            print('WIN',m,P,cnt,G,num[cnt],flush=True)
            return 1
    return 0

if __name__=='__main__':
    for m in range(3,12,2):
        k=0
        for q in permutations(range(1,m)):
            p=[0]*m
            for a,b in zip((0,)+q,q+(0,)):p[a]=b
            if any((p[i]-i)%m==1 for i in range(m)):continue
            t=test(p)
            if t is not None:k+=1
            if t:quit()
        print(m,k,flush=True)

