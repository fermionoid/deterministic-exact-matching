"""Oracle comparison, affine shifts, negative edges, parallel edges and 2-cycles."""
from bounded_cross import solve
from check_tree_cycle import all_pm
from random import Random
from itertools import combinations
from collections import Counter

def instance(sizes,rng,j):
    n=sum(sizes);I=[];A=[];cycles=[];z=0;p=[];offset=0
    for l in sizes:
        S=list(range(z,z+l))
        I.append(S);cycles.append(S.copy())
        A.extend(zip(S,S[1:]+S[:1]));z+=l
        pp=[rng.randrange(2) for _ in S]
        pp[-1]=(sum(pp[:-1])+(j%11==0))%2;p.extend(pp)
    for x,y in combinations(range(n),2):
        if rng.random()<.20:A.append((x,y))
    if j%3==0:A.extend(rng.sample(A,2))
    p.extend(rng.randrange(2) for _ in A[n:])
    if j%19==0:p=[0]*len(A)
    scale=1<<80 if j%21==0 else 1
    cuts=[]
    for _ in range(rng.randrange(n//2+1)):
        S=rng.choice(I);a=rng.randrange(len(S))
        U={(S+S)[i+a] for i in range(rng.randrange(1,len(S),2))}
        for T in I:
            if T!=S and rng.randrange(2):U.update(T)
        cuts.append((U,rng.randrange(1,20)*scale))
    price=[rng.randrange(-10,10)*scale for _ in range(n)]
    def w(x,y,k):
        return (price[x]+price[y]+(rng.randrange(10) if k>=n else 0)
                +sum(c for U,c in cuts if (x in U)^(y in U)))
    E=[(x,y,w(x,y,k),p[k]) for k,(x,y) in enumerate(A)]
    return E,cycles

def check(sizes,E,C,stats):
    n=sum(sizes);v={};cnt=0
    for w,p,t in all_pm(n,E):
        cnt+=1
        if p not in v or w<v[p]:v[p]=w
    st={}
    out=solve(E,C,stats=st)
    assert {p:w for p,(w,t) in out.items()}==v,(E,C,out,v)
    for p,(w,t) in out.items():
        assert sorted(x for i in t for x in E[i][:2])==list(range(n))
        assert w==sum(E[i][2] for i in t) and p==sum(E[i][3] for i in t)%2
    stats.update(st);stats['cases']+=1;stats['pm']+=cnt;stats['levels']+=len(v)
    stats['neg']+=any(w<0 for x,y,w,p in E)
    if len(C)==2 and min(sizes)<=6:
        o=solve(E,C,cap=4,verify=False)
        assert {p:w for p,(w,t) in o.items()}==v
        stats['cap']+=1

if __name__=='__main__':
    rng=Random(18202);stats=Counter()
    for j in range(1000):
        t=rng.choice([2,2,3,4])
        sizes=[2]*t
        for _ in range(rng.randint(0,7-t)):sizes[rng.randrange(t)]+=2
        E,C=instance(sizes,rng,j)
        check(sizes,E,C,stats)
    print(stats)
    for t in [2,4,10,40,100]:
        E=[];C=[];st={}
        for j in range(t):
            a=4*j
            C.append(list(range(a,a+4)))
            E.extend((a+i,a+(i+1)%4,0,0) for i in range(4))
        for j in range(t-1):
            a=4*j
            E.extend([(a+2,a+4,1,0),(a+3,a+5,t-j,1)])
        out=solve(E,C,stats=st)
        assert out[1][0]==3
        print('chain',t,st)
