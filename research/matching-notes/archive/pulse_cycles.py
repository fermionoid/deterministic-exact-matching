"""Independent checks of the Pfaffian coefficients, alternating dynamics, and both pencils."""
from itertools import permutations, combinations
from random import Random

def field(p):
    if p == 2:
        # Binary extension by x^8+x^4+x^3+x+1
        def mul(x,y):
            r=0
            while y:
                if y&1: r ^= x
                x = (x<<1) ^ (0x11b if x&128 else 0)
                y >>= 1
            return r
        q=256
        def add(x,y): return x ^ y
        def neg(x): return x
    else:
        q=p
        def mul(x,y): return x*y%p
        def add(x,y): return (x+y)%p
        def neg(x): return (-x)%p
    def inv(x):
        assert x
        return power(x,q-2)
    def power(x,k):
        if k==0: return 1
        a=power(mul(x,x), k//2)
        return mul(a,x) if k&1 else a
    return q,mul,add,neg,inv

def signed_sets(order):
    n=len(order)
    edges=list(zip(order,order[1:]+order[:1]))
    ans={}
    for d in range(n//2+1):
        for pairs in combinations(edges,d):
            L=[v for e in pairs for v in e]
            if len(set(L))!=2*d: continue
            S=tuple(sorted(L))
            assert S not in ans
            ans[S]=(-1)**sum(a>b for i,a in enumerate(L) for b in L[i+1:])
    return ans

def terms(A,B):
    return [(S,A[S]*B[S]) for S in A.keys() & B.keys()]

def run(n,order,terms,i,X,F,full=False):
    q,mul,add,neg,inv=F
    m=n//2
    C=[0]*(m+1)
    for S,v in terms:
        a=1 if v==1 else neg(1)
        for j in S: a=mul(a,X[j])
        C[len(S)//2]=add(C[len(S)//2],a)
    def rank(columns):
        piv={}
        for v in columns:
            d={k:a for k,a in enumerate(v) if a}
            while d:
                j=min(d)
                if j not in piv:
                    scale=inv(d[j])
                    piv[j]={k:mul(a,scale) for k,a in d.items()}
                    break
                scale=neg(d[j])
                for k,b in piv[j].items():
                    a=add(d.get(k,0),mul(scale,b))
                    if a: d[k]=a
                    else: d.pop(k,None)
        return len(piv)
    A=tuple(range(n))
    adj=[]
    for cycle in [order,A]:
        nb=[None]*n
        for k,v in enumerate(cycle): nb[v]=cycle[k-1],cycle[(k+1)%n]
        adj.append(nb)
    def step(w,s):
        return [add(mul(w[b],X[b]),neg(mul(w[a],X[a]))) for a,b in adj[s%2]]
    w=[0]*n
    for t in range(n):
        if t%2==0: w[i]=add(w[i],C[t//2])
        w=step(w,t)
    assert not any(w)
    w=[int(j==i) for j in A]
    Y=[]
    for t in range(n):
        w=step(w,t)
        if t%2==0: Y.insert(0,w)
    r=rank(Y)
    assert r<=m
    if r==m:
        for d in range(m+1):
            assert rank(Y[:d]+Y[d+1:])==m-1+int(bool(C[d]))
    if full:
        N=n*(n+1)
        for scale in [False,True]:
            H=[]
            for t in range(n):
                for j in A:
                    h=[0]*N
                    h[t*n+j]=neg(inv(X[j])) if scale else 1
                    a,b=adj[t%2][j]
                    h[(t+1)*n+a]=1 if scale else neg(X[j])
                    h[(t+1)*n+b]=neg(1) if scale else X[j]
                    H.append(h)
            Z=[]
            for d in range(m+1):
                h=[0]*N
                h[2*d*n+i]=neg(1)
                Z.append(h)
            assert rank(H+Z)==n*n+r
            for d in range(m+1):
                assert rank(H+Z[:d]+Z[d+1:])==n*n+rank(Y[:d]+Y[d+1:])
    return r==m,{d for d,c in enumerate(C) if c}

def main():
    rng=Random(313)
    for n in (3,5,7,9,11,13,15,17):
        A=tuple(range(n))
        L=signed_sets(A)
        if n<=9:
            cases=((0,)+o for o in permutations(A[1:]) if o[0]<o[-1])
        else:
            cases=[tuple(rng.sample(A,n)) for _ in range(60)]
        fields=[field(2),field(1000003)]
        N=k=0
        for B in cases:
            T=terms(L,signed_sets(B))
            goal={len(S)//2 for S,_ in T}
            for F in fields:
                for i in (range(n) if n<=7 else [N%n]):
                    seen=set()
                    for j in range(12):
                        X=[rng.randrange(1,F[0]) for _ in A]
                        check=(N<4 and i==N%n and j==0 and n<=11)
                        k+=int(check)
                        ok,visible=run(n,B,T,i,X,F,check)
                        if ok: seen|=visible
                        if seen==goal: break
                    assert seen==goal,(n,B,i)
            N+=1
        print(n,'cycles',N,'checked both pencils',k,flush=True)

if __name__=='__main__': main()
