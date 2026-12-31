"""Search without labels. Normalize A=id, B successor, C permutation."""
from itertools import permutations,combinations
from math import gcd
from collections import defaultdict

def cyc(P):
    j=0
    for r in range(len(P)):
        j=P[j]
        if not j:return r==len(P)-1

def triangles(C,o):
    n=len(C)
    N=[(x,(x+1)%n,C[x]) for x in range(n)]
    ans={}
    for i in range(n):
        if o==i:continue
        U=[x for x in range(n) if x!=o and x!=i]
        def rec(t,used,seq):
            if t==len(U):
                yield seq;return
            x=U[t]
            for c,y in enumerate(N[x]):
                if not (used>>y)&1:yield from rec(t+1,used|(1<<y),seq+[(x,c)])
        groups=defaultdict(dict)
        for a,b in combinations(range(3),2):
            for h in rec(0,(1<<N[i][a])|(1<<N[i][b]),[(i,a),(i,b)]):
                T=tuple(sum(1 for x,s in h if s==c) for c in range(3))
                groups[T][a,b]=h
        for T,G in groups.items():
            if len(G)==3:ans[T]=(i,G)
    return ans

if __name__=='__main__':
    for n in (3,5,7,9):
        count=success=common=0
        for V in permutations(range(n)):
            if not cyc(V) or not cyc(tuple((v-1)%n for v in V)):continue
            count+=1
            A=[]
            for o in range(n):
                g=triangles(V,o)
                if not g:break
                A.append(g)
            if len(A)==n:
                success+=1
                if success==1:print('all roots',V,[next(iter(d.items()))[0] for d in A],flush=True)
                D=set.intersection(*(set(d) for d in A))
                if D:
                    common+=1
                    if common==1:
                        T=min(D);print('common',V,T,[d[T][0] for d in A],A[0][T],flush=True)
                    if n>=9:break
        print(n,count,success,common,flush=True)
        if common:break

