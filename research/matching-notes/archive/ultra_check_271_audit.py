"""Additional checks of the supplied porosity module. No supplied test imports."""
from itertools import product,combinations
from random import Random
from collections import Counter
from math import lcm
from porosity import Graph,exact_signs,params,scale
rng=Random(271)
C=Counter()

def signs(n,rows):
    def dot(a,b):return sum(x*y for x,y in zip(a,b))
    p=sum(dot(a,a) for a in rows)
    if not p:return
    ell=(n+1).bit_length()
    k=4*ell
    pairs=[]
    for i,j in combinations(range(n),2):
        w=[x-y for x,y in zip(rows[i],rows[j])]
        if any(w):pairs.append((i,j,(8*k*dot(w,w))**k))
    d=lcm(p,*(a for i,j,a in pairs))
    def value(s):
        z=[dot(s,r) for r in rows]
        return (d//p)*dot(z,z)-sum(n*(d//v)*(z[i]-z[j])**(2*k) for i,j,v in pairs)
    scores=[value(s) for s in product((-1,1),repeat=n)]
    ans=[]
    for j in range(n):
        t=len(scores)//2
        a,b=scores[:t],scores[t:]
        if sum(a)>sum(b):scores=a;ans.append(-1)
        else:scores=b;ans.append(1)
    assert exact_signs(rows,ell,force=True)==tuple(ans)
    C['greedy signs']+=1

def true(V,E):
    if not V:
        yield frozenset()
        return
    x=max(V)
    for e,(u,v,w) in E.items():
        if x==v and u in V:
            for N in true(V-{u,v},E):yield N|{e}

def small(n):
    # Odd order after adding unrelated vertices. Solve a non-contiguous subgraph.
    A=sorted(rng.sample(range(2*n+3),n))
    E=[]
    for i,j in combinations(A,2):
        for c in range(2):
            if rng.random()<.29:E.extend([(j,i,c),(i,j,c)])
    E.extend((v,v,1) for v in A)
    E.extend((k,k+1,k%2) for k in range(2*n+2))
    rng.shuffle(E)
    G=Graph(2*n+3,E)
    first={}
    for i,(u,v,w) in enumerate(E):
        if u!=v:first.setdefault((min(u,v),max(u,v),w),i)
    assert G.E=={i:r for r,i in first.items()}
    PM=list(true(set(A),G.E))
    T={sum(E[i][2] for i in N) for N in PM}
    ans=G.solve(tuple(A[::-1]))
    assert set(ans)==T
    assert all(N in PM and G.w(N)==v for v,N in ans.items())
    C['induced']+=1
    if PM:
        for t in range(min(T),max(T)+1):
            M=G.endpoint(tuple(A),t,min(T),max(T))
            assert (M is not None)==(t in T)
            if M is not None:assert M in PM and G.w(M)==t
            C['endpoint']+=1
        X=rng.choice(PM)
        for k in range(n//2+1):
            R=set(rng.sample(A,rng.randrange(len(A)+1)))
            aim={M for M in PM if len(X-M)<=k and not any(R.intersection(E[i][:2]) for i in X-M)}
            actual=list(G.near(X,k,R))
            assert len(actual)==len(aim) and set(actual)==aim
            C['near']+=1

def checkscale():
    for m in [1,2,443,444,4096,8965,16384,26000,39000,54321,85133]:
        for shift in (-2,-1,0,1,2):
            n=(1<<m)+shift
            if n<2:continue
            ell=(n+1).bit_length()
            h=scale(n)
            assert (h==1 or (h*ell*ell)**443<=n) and n<((h+1)*ell*ell)**443
            for d in (3,3+(h*ell)**3*(1<<20)-1):
                ok,R,f=params(n,d,h)
                L=2000*40000**7*d**21*ell
                a=40*d*(L+1)*h
                assert R==4*d*(a+L)
                J0=8*10**6*d**5*(a//(2*h)+1)
                R0=4*d*(a//(2*h)+L)
                J=J0*(R*R0+1)
                assert all(f(j)==J0*(j*R0+1) for j in (1,2,3,R))
                cap=8*10**6*h*d**5*(R**2*(4*J+2*R+2)+1)*(a+1)
                assert ok==(n>=max(cap,h*(J+R)))
                C['big passed' if ok else 'big rejected']+=1

def center():
    E=[(v,v+1,c) for v in range(0,40,2) for c in (0,1)]
    G=Graph(40,E)
    X=frozenset(range(0,40,2))
    for r in range(3,13):
        Y=G.center(X,r,2,lambda q:q-1)
        assert Y is not None and G.w(Y)==r and len(Y)==20 and len(G.vertices(Y))==40
        C['synthetic center']+=1

if __name__=='__main__':
    for n in range(2,8):
        for j in range(7):
            A=[tuple(rng.randrange(-10,11)*(1<<rng.choice([0,1,18,80])) for _ in range(n)) for _ in range(n)]
            if j==0:A[-1]=A[0]
            signs(n,A)
    for n in (2,4,6,8):
        for _ in range(24):small(n)
    center()
    checkscale()
    print(C)
