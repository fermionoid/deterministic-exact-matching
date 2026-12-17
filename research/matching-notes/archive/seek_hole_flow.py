from hole_flow import *
from random import Random
from tour_winding import perms
import sys

def truths(n,C):
    edges=[[i+1] if i<2*n else [] for i in range(2*n+1)]
    for a,b in C:
        a,b=sorted((a,b))
        edges[a].append(b)
    @lru_cache(None)
    def rec(X):
        if not X:return {(0,0)}
        i=(X&-X).bit_length()-1
        c=set()
        for k,j in enumerate(edges[i]):
            if X>>j&1:
                for t,h in rec(X^(1<<i)^(1<<j)):
                    c.add((t+(1 if k else 1-i%2),h+int(k>0)))
        return c
    return {(v,t,h) for v in range(2*n+1) for t,h in rec((1<<(2*n+1))-1-(1<<v))}
def instances(n,shape,N,rng):
    for i in range(N):
        if shape=='perm':
            p=rng.sample(range(n+1),n)
            if any(p[i] in (i,i+1) for i in range(n)):continue
            C=tuple((2*j+1,2*b) for j,b in enumerate(p))
        elif shape=='gen':
            p=rng.sample(range(2*n+1),2*n)
            C=tuple(zip(p[::2],p[1::2]))
            if any(abs(a-b)==1 for a,b in C):continue
        elif shape=='shift':
            if i+2>=n+1:break
            C=tuple((2*j+1,2*((j+i+2)%(n+1))) for j in range(n))
        else:raise ValueError()
        yield C
def search(shape,lo,hi,N):
    rng=Random(859)
    for n in range(lo,hi+1):
        stats=Counter()
        for C in instances(n,shape,N,rng):
            stats['instances']+=1
            T=truths(n,C)
            q=sorted((len(A),st) for v in range(2*n+1) for t in range(4,n+1)
                     for k in range(3,t+1) if (st:=(v,t,k)) not in T and len(A:=dag(n,C,st))>=12)
            stats['all']+=len(q)
            for size,st in q[:-6:-1]:
                stats['lp']+=1
                if feasible(n,C,st):
                    print('gap',n,shape,C,st,size,stats,flush=True)
                    return
            for st in sorted(T)[-1:]:
                assert feasible(n,C,st),(C,st)
        print(shape,n,stats,flush=True)
if __name__=='__main__':search(sys.argv[1],*map(int,sys.argv[2:]))
