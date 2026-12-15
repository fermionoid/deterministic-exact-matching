from slot_tree import solve
from check_switch import adjacent,exceptions,tree
from check_tree_cycle import all_pm
from itertools import combinations
from random import Random
from collections import Counter

def valid(L):
    V=sorted(x for e in L for x in e[:2])
    if any((x-y)%2==0 for x,y in zip(V,V[1:]+V[:1])):return False
    M=[tuple(sorted(e[:2])) for e in L]
    if not tree(M):return False
    return all(not (L[i][4]&L[j][4]) for i,j in exceptions(M,adjacent(M)))

def brute(n,E):
    cand={}
    def rec(L,w,t,mask,j):
        if L and valid(L):
            if t not in cand or w<cand[t]:cand[t]=w
        for k in range(j,len(E)):
            a,b,c,p,r=E[k]
            m=1<<a|1<<b
            if not m&mask:rec(L+[E[k]],w+c,t^p,mask|m,k+1)
    rec([],0,0,0,0)
    return cand
def compare(n,E,ref=None):
    out=solve(n,E)
    if ref is None:ref=brute(n,E)
    assert {p:s for p,(s,t) in out.items()}==ref,(n,E,out,ref)
    for p,(s,t) in out.items():
        L=[E[j] for j in t]
        assert len(set(x for e in L for x in e[:2]))==2*len(L)
        assert valid(L) and sum(e[2] for e in L)==s and sum(e[3] for e in L)%2==p

def check_match(n,k,rng,stats):
    # Independent resource edges outside D. Add odd-cut prices and subtract
    # endpoint potentials zeroing D and F to allow negative chord prices.
    N=n+2*k
    E=[(i,(i+1)%n) for i in range(n)]+[(n+2*j,n+2*j+1) for j in range(k)]
    F=E[n:]
    E.extend((u,v) for u,v in combinations(range(n),2) if rng.random()<.13)
    for u,v in F:
        for x in range(n):
            if rng.random()<.24:E.append((x,u))
            if rng.random()<.24:E.append((x,v))
    cuts=[]
    for _ in range(1+rng.randrange(6)):
        if not k or rng.randrange(2):
            a=rng.randrange(n)
            S={(a+i)%n for i in range(1,rng.randrange(2,n+1,2))}
            for e in F:
                if rng.randrange(2):S.update(e)
        else:
            v=rng.randrange(n,N);S={v}
            for e in F:
                if v not in e and rng.randrange(2):S.update(e)
        cuts.append((S,rng.randrange(1,9)))
    def cost(a,b):return sum(w for S,w in cuts if (a in S)^(b in S))
    pot=[0]*N
    for i in range(1,n):pot[i]=cost(i-1,i)-pot[i-1]
    for u,v in F:pot[u]=cost(u,v)
    T=[]
    for j,(u,v) in enumerate(E):
        w=cost(u,v)-pot[u]-pot[v]
        if j<n+k:assert w==0
        else:w+=rng.randrange(4)
        T.append((u,v,w,0 if j<n+k else rng.randrange(2)))
    opt={}
    for w,p,M in all_pm(N,T):
        stats['pm']+=1
        assert w>=0
        if p not in opt or w<opt[p]:opt[p]=w
    L=[x+(0,) for x in T[n+k:] if x[1]<n]
    for j,(u,v) in enumerate(F):
        for a,b,w,p in T[n+k:]:
            if b!=u:continue
            for x,y,c,q in T[n+k:]:
                if y==v and x!=a:L.append((a,x,w+c,p^q,1<<j))
    out=solve(n,L)
    assert (out.get(1) or (None,))[0]==opt.get(1),(T,L,out,opt)
    stats['true']+=1;stats['change']+=1 in opt
    stats['negative']+=any(e[2]<0 for e in L)
if __name__=='__main__':
    rng=Random(6002);stats=Counter()
    from fractions import Fraction
    for n in [2000,2002,1000000]:
        compare(n,[(1,n-2,-5,1,0)],{1:-5})
        compare(n,[(0,n-2,11,1,0)],{})
        compare(n,[(1,3,-4,0,0),(2,n-2,Fraction(1,7),1,3)],{1:Fraction(-27,7)})
        stats['long']+=3
    for _ in range(100):
        n=2*rng.randrange(60,110)
        active=rng.sample(range(n),rng.randrange(2,12))
        E=[(a,b,rng.randrange(-5,5),rng.randrange(2),rng.randrange(8)) for a,b in
           [rng.sample(active,2) for _ in range(rng.randrange(1,14))]]
        compare(n,E);stats['sparse']+=1
    rng=Random(6002)
    for _ in range(320):
        n=2*rng.randrange(1,7)
        E=[(a,b,rng.randrange(-25,25),rng.randrange(2),rng.randrange(4)) for a,b in
           [rng.sample(range(n),2) for _ in range(rng.randrange(1,18))]]
        compare(n,E);stats['formal']+=1
    for n in range(2,8):
        for j in range(35):
            M=[(0,1)]
            for d in range(1,n):
                t=rng.randrange(2*d)
                def off(x):return x+(x>=t)+(x>t)
                M=[(off(x),off(y)) for x,y in M]+[(t,t+2)]
            E=[(a,b,-1,1,rng.randrange(3)) for a,b in M]
            compare(2*n,E);stats['trees']+=1
    print(stats,flush=True)
    for _ in range(560):check_match(2*rng.randrange(1,6),rng.randrange(1,6),rng,stats)
    print(stats)
