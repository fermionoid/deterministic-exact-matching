"""Review 284: direct physical PM enumeration, Gaussian elimination and Pfaffian
recursion over prime fields. Does not use any of the mainline test programs."""
from itertools import combinations
from random import Random
from collections import Counter


def det_data(A,p):
    n=len(A)
    T=[row[:]+[int(i==j) for j in range(n)] for i,row in enumerate(A)]
    r=0
    for col in range(n):
        a=next((i for i in range(r,n) if T[i][col]%p),None)
        if a is None:continue
        T[r],T[a]=T[a],T[r]
        h=pow(T[r][col],-1,p)
        T[r]=[(h*x)%p for x in T[r]]
        for i in range(n):
            if i!=r and T[i][col]:
                T[i]=[(x-T[i][col]*y)%p for x,y in zip(T[i],T[r])]
        r+=1
    return r,[[(-x)%p for x in v[n:]] for v in T] if r==n else None


def pf(A,p,I):
    if not I:return 1
    u=I[0]
    return sum((-1)**(j+1)*A[u][v]*pf(A,p,I[1:j]+I[j+1:])
               for j,v in enumerate(I) if j and A[u][v])%p


def array(n,es,x,p,w,a):
    K=[[0]*n for _ in range(n)]
    for t,(i,j,r) in zip(x,es):
        K[i][j]=(K[i][j]+t*pow(w,r*a,p))%p
        K[j][i]=-K[i][j]%p
    return K


def true_pm(U,es):
    if not U:
        yield (),0,1
        return
    i=min(U)
    for t,(u,j,c) in enumerate(es):
        if u==i and j in U:
            for M,b,s in true_pm(U-{i,j},es):
                # Count crossings directly, without Pfaffian expansion.
                neg=sum(es[v][0]<j<es[v][1] for v in M)
                yield (t,)+M,c+b,(-1)**neg*s


def sub(W,I):
    return [[W[i][j] for j in I] for i in I]


def check(n,es,p,q,w,rng,cnt):
    m=n//2
    V=tuple(range(n))
    sols=list(true_pm(set(V),es))
    target=[M for M,c,s in sols if c%q==0]
    S=sorted(set(range(m)).intersection(*map(set,target)))
    if not S:return
    idx=[u for j in S for u in (2*j,2*j+1)]
    for _ in range(8):
        x=[1]*m+[rng.randrange(p) for _ in es[m:]]
        K=[array(n,es,x,p,w,a) for a in range(q)]
        b=[pf(A,p,V) for A in K]
        if all(b):break
    else:
        cnt['singular_skips']+=1
        return
    cnt['passed']+=1
    cnt['nonunique']+=len(target)>1
    cnt['parallel']+=len({e[:2] for e in es})<len(es)
    cnt['fourplus']+=len(S)>=4
    R=[det_data(A,p)[1] for A in K]
    W=[sub(A,idx) for A in R]
    for i,K0 in enumerate(K):
        sm=0
        for M,c,s in sols:
            t=s*pow(w,i*c,p)
            for j in M:t=t*x[j]%p
            sm+=t
        assert sm%p==b[i]
        for a in range(0,len(idx),2):
            W[i][a][a+1]=(W[i][a][a+1]-1)%p
            W[i][a+1][a]=(W[i][a+1][a]+1)%p
    for mask in range(1<<len(S)):
        loc=tuple(i for i in range(len(idx)) if mask>>(i//2)&1)
        I=tuple(idx[i] for i in loc)
        J=tuple(i for i in V if i not in I)
        c1=c2=0
        for a in range(q):
            u=pf(K[a],p,J)
            assert u==b[a]*pf(R[a],p,I)%p
            c1+=u
            c2+=b[a]*pf(W[a],p,loc)
        assert (c1-sum(b))%p==0
        assert (c2-(0 if mask else sum(b)))%p==0
        cnt['subsets']+=1
    if len(es)>m:
        j=rng.randrange(m,len(es))
        for a in range(q):
            # W=N/b. Check common-denominator changes directly on the full inverse.
            # N=bR. The subtraction of J does not change the difference.
            def change(t):
                y=x[:]
                y[j]=(y[j]+t)%p
                A=array(n,es,y,p,w,a)
                h=pf(A,p,V)
                if not h:return None
                return h,det_data(A,p)[1]
            choices=[]
            for t in range(1,p):
                v=change(t)
                if v:choices.append((t,*v))
                if len(choices)==2:break
            coeff=None
            for t,h,D in choices:
                diff=[[(r-s)%p for r,s in zip(row1,row2)] for row1,row2 in zip(D,R[a])]
                assert det_data(diff,p)[0]<=2
                form=[[(h*b[a]*pow(t,-1,p)*r)%p for r in row] for row in diff]
                if coeff is not None:assert coeff==form
                coeff=form
                cnt['shifts']+=1


if __name__=='__main__':
    rng=Random(284)
    for p,q,w in [(3,2,2)]+[(13,q,pow(2,12//q,13)) for q in (1,2,3,4,6)]:
        assert pow(w,q,p)==1 and all(pow(w,j,p)!=1 for j in range(1,q))
        cnt=Counter()
        for _ in range(120):
            m=rng.randrange(3,6)
            n=2*m
            es=[(i,i+1,0) for i in range(0,n,2)]
            for i,j in combinations(range(n),2):
                for _ in range(rng.choice([0,0,0,0,0,1,1,2])):
                    es.append((i,j,rng.randrange(-5,6)))
            check(n,es,p,q,w,rng,cnt)
        print(p,q,dict(cnt))

