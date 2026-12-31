"""Reproduce the support signatures, rank counts and disjoint-cycle comparison."""
from itertools import combinations
from collections import Counter
from math import comb
from random import Random
from kernel_hunt import rank2,blocks,vec,bits

def rank(A,p):
    B={}
    for R in A:
        Z=list(R)
        for i in range(len(Z)):
            if not Z[i]%p:continue
            if i not in B:
                t=pow(Z[i],-1,p)
                B[i]=[t*x%p for x in Z]
                break
            t=Z[i]
            Z=[(a-t*b)%p for a,b in zip(Z,B[i])]
    return len(B)

def matrix(n,E,p):
    A=[[0]*n for _ in range(n)]
    for u,v,c,a in E:
        A[u][v]=(A[u][v]+a)%p
        A[v][u]=-A[u][v]%p
    return A

def signed(n,E,p):
    Z=[[] for _ in range(n)]
    for i,(u,v,c,a) in enumerate(E):
        assert u<v
        if a%p:Z[u].append((i,v,c,a%p))
    def part(U):
        if not U:yield 0,0,1;return
        u=next(bits(U))
        for i,v,c,a in Z[u]:
            if not U>>v&1:continue
            sign=1 if bin(U% (1<<v)).count('1')%2 else -1
            for M,w,z in part(U^(1<<u)^(1<<v)):yield M|(1<<i),w+c,z*sign*a%p
    return list(part((1<<n)-1))

def examine(n,E,p):
    S=signed(n,E,p)
    r=rank(matrix(n,E,p),p)
    assert r%2==0
    s=(n-r)//2
    counts=Counter(c for M,c,z in S)
    if not S:return 0,0,0,0
    a=min(counts);D=max(counts)-a
    checked=0
    for c,f in counts.items():
        t=c-a
        d=max(j for j in range(t,D+1) if comb(j,t)%p)
        assert f>=1<<max(0,s-d)
        checked+=1
        for u in range(D+1):
            assert int(u==t)==sum((-1)**(j-t)*comb(j,t)*comb(u,j) for j in range(t,d+1))%p
    for q in [p,p*p]:
        Q=Counter(w%q for M,w,z in S)
        for C,k in Q.items():assert k>=1<<max(0,s-q+1)
    T=Counter()
    for M,w,z in S:
        for i in range(s):
            for d in combinations(bits(M),i):
                T[d]+=z
    assert all(x%p==0 for x in T.values())
    return len(S),checked,len(T),int(s>=2)

def main():
    M=[(0,7),(1,4),(2,5),(3,6)]
    L=127
    E=[(u,v,1,1) for u,v in M]+[(i,i+1,0,1) for i in range(7)]
    assert rank2(vec(M,L))==4
    assert blocks(M,L)==(1,5)
    print('8 points',examine(8,E,2),[list(bits(F)) for F,w,z in signed(8,E,2)])
    rng=Random(25796)
    totals=[0]*4
    for p in [2,3,5,7]:
        for _ in range(400):
            n=rng.choice([2,4,6,8,10])
            E=[(i,j,rng.randint(-2,3),rng.randrange(p)) for i,j in combinations(range(n),2) if rng.random()<.52 or (i%2==0 and j==i+1)]
            for i in range(rng.randrange(3)):
                u,v=sorted(rng.sample(range(n),2))
                E.append((u,v,rng.randrange(-1,3),rng.randrange(p)))
            totals=[a+b for a,b in zip(totals,examine(n,E,p))]
    for k in range(1,5):
        T=[(u+8*j,v+8*j,c,1) for j in range(k) for u,v,c,_ in [(u,v,1,1) for u,v in M]+[(i,i+1,0,1) for i in range(7)]]
        T+=[(8*j-1,8*j,0,0) for j in range(1,k)]
        if k<=2:print('blocks',k,examine(k*8,T,2))
        else:
            assert len(signed(k*8,T,2))==6**k
            assert rank(matrix(k*8,T,2),2)==4*k
    print('1600 graphs: valid PM / weights / low degree sums / s>=2',totals)
    totals=[0]*4
    for p in [2,3,5,7]:
        for _ in range(80):
            n=rng.choice([8,10])
            a=rng.randint(1,n//2-2)
            U=[[rng.randrange(p) for i in range(n)] for j in range(a)]
            V=[[rng.randrange(p) for i in range(n)] for j in range(a)]
            E=[]
            for i,j in combinations(range(n),2):
                w=sum(u[i]*v[j]-v[i]*u[j] for u,v in zip(U,V))%p
                if w:E.append((i,j,rng.randrange(2),w))
            assert rank(matrix(n,E,p),p)<=2*a
            totals=[x+y for x,y in zip(totals,examine(n,E,p))]
    print('320 low rank graphs: valid PM / weights / low degree sums / s>=2',totals)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('run with assertions')
    main()
