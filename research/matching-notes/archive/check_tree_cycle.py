from random import Random
from collections import Counter
from itertools import combinations
from tree_cycle import solve

def all_pm(n,E):
    A=[[] for i in range(n)]
    for j,(a,b,w,p) in enumerate(E):
        A[a].append((b,j));A[b].append((a,j))
    def rec(S,c,p,M):
        if not S:
            yield c,p,M
            return
        v=min(S)
        for z,j in A[v]:
            if z in S:
                yield from rec(S-{v,z},c+E[j][2],p^E[j][3],M+[j])
    yield from rec(set(range(n)),0,0,[])
def check(n,E,count):
    truth={};num=0
    for w,p,M in all_pm(n,E):
        num+=1
        if p not in truth or w<truth[p][0]:
            truth[p]=w,M
    out=solve(n,E,list(range(n)),verify=True)
    assert {k:v[0] for k,v in out.items()}=={k:v[0] for k,v in truth.items()},(n,E,out,truth)
    for p,(w,F) in out.items():
        assert sorted(v for i in F for v in E[i][:2])==list(range(n))
        assert sum(E[i][2] for i in F)==w and sum(E[i][3] for i in F)%2==p
    count['cases']+=1;count['PM']+=num;count['levels']+=len(out)
    if any(w<0 for a,b,w,p in E[n:]):count['negative']+=1
def case(n,rng,j):
    H=[(i,(i+1)%n) for i in range(n)]
    H+=[(a,b) for a,b in combinations(range(n),2) if rng.random()<.31]
    H+=rng.sample(H,rng.randrange(2))
    P=[rng.randrange(2) for _ in H]
    P[n-1]=(sum(P[:n-1])+(j%9==0))%2
    if j%13==0:P=[0]*len(H)
    scale=2**130 if j%23==0 else 1
    cuts=[]
    if n>=6:
        for _ in range(rng.randrange(1,n+1)):
            a=rng.randrange(n);d=rng.randrange(3,n-2,2)
            cuts.append(({(a+i)%n for i in range(d)},scale*rng.randint(1,50)))
    def cost(a,b):return sum(w for S,w in cuts if (a in S)^(b in S))
    pi=[0]
    for i in range(n-1):pi.append(cost(i,i+1)-pi[-1])
    assert pi[-1]==cost(n-1,0)
    return [(a,b,cost(a,b)-pi[a]-pi[b]+(rng.randrange(7) if i>=n else 0),P[i]) for i,(a,b) in enumerate(H)]

if __name__=='__main__':
    rng=Random(1762);C=Counter()
    for j in range(640):
        n=rng.randrange(1,8)*2
        check(n,case(n,rng,j),C)
    print(C,flush=True)
    for d in [1,2,3,4,5,6,7]:
        n=2*d
        M=[(0,1)]
        for i in range(d-1):
            z=rng.randrange(2*i+2)
            def shift(a):return a+2 if a>z else a+1 if a==z else a
            M=[(shift(x),shift(y)) for x,y in M]+[(z,z+2)]
        from signed_partition import partition
        good=partition(M,sum(1<<i for i in range(0,n,2)))[1]
        F=(1<<d)-1
        labels=[h for h in range(1<<d) if bin(h).count("1")%2 and all(s==F or not bin(s&h).count("1")%2 for s in good)]
        if labels:
            E=[(i,(i+1)%n,0,0) for i in range(n)]+[(a,b,1,(labels[0]>>j)&1) for j,(a,b) in enumerate(M)]
            check(n,E,C);assert solve(n,E,list(range(n)))[1][0]==d
    print(C)
