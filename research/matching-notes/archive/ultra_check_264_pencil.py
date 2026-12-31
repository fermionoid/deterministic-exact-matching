"""Exact independent Pfaffian coefficient and row-rank checks, standard library only."""
from collections import Counter
from math import gcd
from itertools import combinations, product
from functools import lru_cache
from random import Random
from ultra_check_263_width import bits,oracle

R=Random(264)
fees=[(),(0,),(1,),(0,1)]
stats=Counter()

def trim(x):
    while x and not x[-1]:x.pop()
    if not x:return []
    g=gcd(*x)
    return [v//g for v in x]

def pgcd(x,y):
    x,y=trim(list(x)),trim(list(y))
    while y:
        while len(x)>=len(y):
            a,b=x[-1],y[-1]
            x=trim([u*b-a*v for u,v in zip(x,[0]*(len(x)-len(y))+y)])
        x,y=y,x
    return x

def rank(matrix):
    pivot={}
    for row in matrix:
        row=trim(row)
        while row and len(row) in pivot:
            b=pivot[len(row)]
            row=trim([a*b[-1]-u*row[-1] for a,u in zip(row,b)])
        if row:pivot[len(row)]=row
    return len(pivot)

def cofactors(n,E,x):
    adj=[[] for v in range(n)]
    for (u,v,w),a in zip(E,x):
        u,v=sorted((u,v))
        adj[u].append((v,w,a))
    @lru_cache(None)
    def pf(T):
        if not T:return [1]
        i=(T&-T).bit_length()-1
        Z=[0]*(T.bit_count()//2+1)
        for j,w,a in adj[i]:
            if not T>>j&1:continue
            s=1 if (T&((1<<j)-1)).bit_count()%2 else -1
            for h,c in enumerate(pf(T^(1<<i)^(1<<j))):
                Z[h+w]+=s*a*c
        return Z
    return [[(-1)**v*a for a in pf(((1<<n)-1)^(1<<v))] for v in range(n)]

def verify(n,E,trials,x=None):
    adj,pm=oracle(n,E)
    full=(1<<n)-1
    spec={i:list(bits(pm(full^(1<<i)))) for i in range(n)}
    D=[i for i in spec if spec[i]]
    if not D or len(set(D)|{j for i in D for j,c in adj[i]})!=n:return
    for _ in range(100):
        f=cofactors(n,E,x if x is not None else [R.randrange(-31,32) for e in E])
        if any(not f[i][min(spec[i])] or not f[i][max(spec[i])] for i in D):continue
        common=[]
        for v in D:common=pgcd(common,f[v][min(spec[v]):])
        if len(common)==1:break
    else:raise AssertionError((E,x))
    stats['graphs']+=1
    for L,p in trials:
        T={d+c for v in D for d in L[v] for c in spec[v]}
        if not T:continue
        expanded=[]
        original=[]
        def row(v,d):return {d+j:x for j,x in enumerate(f[v]) if x}
        for v in D:
            g=[p[i]+w for i,w in adj[v]]
            l=list(L[v])
            original.extend(row(v,d) for d in l)
            if l:g.extend([min(l),max(l)+1])
            if g:expanded.extend(row(v,d) for d in range(min(g),max(g)))
        def rnk(rows,a,b):
            return rank([[r.get(j,0) for j in range(a,b+1)] for r in rows])
        lo=min(min(r) for r in expanded)
        hi=max(max(r) for r in expanded)
        assert lo<=min(T)<=max(T)<=hi
        assert rnk(expanded,lo,hi)==hi-lo+1,(E,L,p,f)
        k=len(expanded)-len(original)
        r=rnk(original,min(T),max(T))
        assert r>=max(T)-min(T)+1-k
        stats['tests']+=1
        stats['deficient']+=int(r<max(T)-min(T)+1)
        if x is not None:
            print("example",f,T,k,r)
            assert T=={0,1,2} and k==1 and r==2 and all(not v.get(1,0) for v in original)
if __name__=='__main__':
    verify(5,[(1,3,0),(1,3,1),(2,4,0),(2,4,1),(0,3,0),(1,4,0)],
           [([(0,),(),(0,),(),()],[0]*5)],[1,1,1,-1,1,1])
    for w in product(range(4),repeat=3):
        E=[(i,j,k) for (i,j),u in zip(combinations(range(3),2),w) for k in bits(u)]
        verify(3,E,product(product(fees,repeat=3),product(range(-1,2),repeat=3)))
    print("including example",stats)
    for n in (5,7,9,11):
        for i in range(80):
            E=[(i,j,c) for i,j in combinations(range(n),2) for c in range(2) if R.random()<.31]
            verify(n,E,[([R.choice(fees) for v in range(n)],[R.randrange(-3,4) for v in range(n)]) for _ in range(20)])
    print("total",stats)
