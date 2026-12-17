"""Explore residual exchanges for k=h+2. Labels are integers 0,...,D-1."""
from itertools import combinations, permutations
from collections import Counter, defaultdict
from random import Random
from odd_gap_search import rows

def project(order,S):
    D=len(order)
    idx={x:i for i,x in enumerate(order)}
    A=sorted(idx[i] for i in S)
    rep={}
    add=set()
    avoid=set()
    gaps=[]
    for i,j in zip(A,A[1:]+[A[0]+D]):
        if not (j-i)&1:return None
        l,r=order[i],order[j%D]
        gaps.append((j-i-1)//2)
        for t in range(i+1,j):
            u=order[t%D]
            rep[u]=l if (t-i)%2==0 else r
            for h in range(t+1,j,2):
                v=order[h%D]
                (add if (t-i)%2==1 else avoid).add(frozenset((u,v)))
    return rep,add,gaps

def legal(A,B,S):return project(A,S) is not None and project(B,S) is not None

def analyze(n,k,B,S):
    A=list(range(n))
    a,E,g=project(A,S)
    b,F,f=project(B,S)
    X=set(a)
    loops={x for x in a if a[x]==b[x]}
    coins=Counter((a[x],b[x]) for x in X)
    return dict(loops=len(loops),maxarc=max(coins.values()),arcs=len(coins),maxgap=max(f+g),
        nred=(sum(x>0 for x in f),sum(x>0 for x in g)),biggap=sum(x>=2 for x in f+g),
        totaladd=len(E)+len(F),shared=len(E&F))

def run(n,k,limit=10**5):
    rng=Random(n+k)
    Ss=[tuple(t) for t in rows(n,k-2)]
    Ts=[tuple(t) for t in rows(n,k)]
    ST=set(Ts)
    SS=set(Ss)
    t=Counter();cases=[];stats=defaultdict(Counter)
    for idx in range(limit):
        B=[0]+rng.sample(range(1,n),n-1)
        if any(tuple(sorted(B[i] for i in T)) in ST for T in Ts):continue
        sol=[tuple(sorted(B[i] for i in S)) for S in Ss if tuple(sorted(B[i] for i in S)) in SS]
        # Restricted orbit statistics
        if not sol: t[0]+=1;continue
        for S in sol:
            h=analyze(n,k,B,S)
            for u,v in h.items():stats[u][v]+=1
        t[len(sol)]+=1;cases.append((B,sol))
        if len(cases)>1000:break
    print(n,k,"NO",sum(t.values()),"support",t.most_common(12),flush=True)
    for u,v in stats.items():print(" ",u,v.most_common(16))
    if cases:print(cases[0][0],cases[0][1][:4])
    return cases

if __name__=="__main__":
    for n,k in [(7,5),(9,5),(11,5),(11,7),(13,7),(15,7)]:
        run(n,k,30000)
