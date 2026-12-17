"""Direct tests against all matchings and all vertex subsets."""
from regular_parity import solve, truncated, exact_width, certificate, greedy_width, cap_for
from paired_minors_search import Case
from itertools import combinations
from random import Random
from collections import Counter
from functools import lru_cache

def bits(t):
    while t:
        a=t&-t
        yield a.bit_length()-1
        t^=a
def PC(u):return bin(u).count("1")

def sample(rng,i):
    a=rng.randrange(2,6)
    n=2*a
    if i%4==0:
        ed=[(j,(j+1)%n) for j in range(n)]
    if i%4==1:
        adj=[0]*a
        ed=[]
        for j in range(1,a):
            t=rng.randrange(j)
            ed.extend([(2*t,2*j+1),(2*j,2*t+1)])
            adj[t]+=1;adj[j]+=1
        k=max(adj)+1
        for j,c in enumerate(adj):ed.extend([(2*j,2*j+1)]*(k-c))
    if i%4==2:
        ed=[(j, j+a) for j in range(a)]+[(j+b, (j+1)%a+b) for j in range(a) for b in (0,a)]
    if i%4==3:
        # Base odd and even cycles on the same vertex set plus an even cycle.
        ed=[(j,(j+1)%n) for j in range(n)]
        L=list(range(n))
        rng.shuffle(L)
        ed.extend([(L[j],L[(j+1)%n]) for j in range(n)])
    s=[rng.randint(-8,8) for _ in range(n)]
    E=[];base={};D=[]
    for u,v in ed:
        e=tuple(sorted((u,v)))
        if e not in base or rng.randrange(2):
            base[e]=len(E);E.append((u,v,s[u]+s[v],rng.randrange(2)))
        D.append(base[e])
    for j in range(rng.randrange(n,2*n+1)):
        u,v=rng.sample(range(n),2)
        E.append((u,v,s[u]+s[v]+rng.randrange(20),rng.randrange(2)))
    return n,E,D
def compare(n,E,D,rng,stats):
    k,z=certificate(n,E,D)
    w=exact_width(n,E,D)
    assert w<=greedy_width(n,E,D)
    A=Case(n,[e[:3] for e in E])
    stats['graphs']+=1
    stats['PM']+=len(A.pm)
    sym=sum(1<<i for i,e in enumerate(E) if e[3])
    dset=set(D)
    def price(m):return sum(E[i][2] for i in bits(m))
    def parity(m):return PC(m&sym)%2
    def optimize(upper):
        @lru_cache(None)
        def possible(m):
            v=0
            for j in bits(m):v|=A.pins[j]
            if sum(PC(A.pins[i]&v)==1 for i in D)>upper:return False
            if PC(m)<=1:return True
            a=(m-1)&m
            while a:
                if possible(a) and possible(m^a):return True
                a=(a-1)&m
            return False
        ans={}
        for c,m in A.pm:
            p=parity(m)
            if p not in ans and possible(m):ans[p]=c
        return ans
    def check(S,V):
        assert {p:v for p,(v,T) in S.items()}==V
        for p,(c,T) in S.items():
            m=sum(1<<i for i in T)
            assert sorted(x for i in T for x in E[i][:2])==list(range(n))
            assert price(m)==c and parity(m)==p
    expected=optimize(len(D))
    check(solve(n,E,D),expected)
    cap=rng.randrange(0,min(10,len(D))+1)
    limited=optimize(cap)
    check(truncated(n,E,D,cap),limited)
    if limited==expected:stats['limited_hit']+=1
    for p in expected:
        sols=[(c,sum(i not in dset for i in bits(m)),m) for c,m in A.pm if parity(m)==p]
        c,_,m=min(sols)
        far=[i for i in bits(m) if all(A.pins[i]!=A.pins[j] for j in D)]
        if not far:continue
        stats['remote']+=1
        for _,_,o in sols:
            if all(i in dset or m>>i&1 for i in bits(o)):
                assert all(o>>i&1 for i in far)
        C=[sum(PC(A.pins[i]&v)==1 for i in D+list(bits(m))) for v in range(1<<(n-1)) if PC(v)%2 and 1<PC(v)<n-1]
        if k+1 in C:stats['cut']+=1
        else:stats['atom']+=1
if __name__=='__main__':
    rng=Random(237504)
    stats=Counter()
    for i in range(480):
        n,E,D=sample(rng,i)
        compare(n,E,D,rng,stats)
    print(stats)
