"""Check the cubic obstruction using only local perfect matchings and cut enumeration."""
from functools import lru_cache
from itertools import product

@lru_cache(None)
def graph(n):
    W={}
    def put(a,b,c): W[min(a,b),max(a,b)]=c
    for t in range(n):
        v=14*t
        for j in range(5):
            put(v+j,v+(j+1)%5,1)
            put(v+5+j,v+5+(j+2)%5,0)
            if j>=2: put(v+j,v+5+j,0)
            else:
                x=v+10+2*j
                for a,b in ((v+j,x),(x,x+1),(x+1,v+5+j)): put(a,b,0)
        if n>1:
            u=14*((t+1)%n)
            put(v+12,u+11,1)
            put(v+13,u+10,1)
    A=[[] for i in range(14*n)]
    for a,b in W:
        A[a].append(b)
        A[b].append(a)
    assert n==1 or all(len(r)==3 for r in A)
    return W,A

def matchings(W,A,mask):
    if not mask:
        yield ()
        return
    j=(mask&-mask).bit_length()-1
    for i in A[j]:
        if mask>>i&1:
            for M in matchings(W,A,mask^1<<i^1<<j):
                yield M+((j,i),)

def matrix():
    W,A=graph(1)
    allm=list(matchings(W,A,16383))
    assert sorted(sum(W[e] for e in M) for M in allm)==[0,2,2,2,2,2]
    narrow=set()
    for s in range(1,1<<13):
        if all(sum(((s>>a)^(s>>b))&1 for a,b in M)==1 for M in allm):
            narrow.add(s)
    want={1<<j for j in range(14)}
    for j in range(2):
        for v in (j,j+5): want.add(1<<v|3<<(10+2*j))
    assert narrow=={min(s,16383^s) for s in want}
    print('one subdivided block, PM and unit cuts modulo complement',len(allm),len(narrow))
    W2,A2=graph(2)
    # State x on link means taken red edges 12->11 (bit 0), 13->10 (bit 1).
    T={}
    for x,y in product(range(4),repeat=2):
        mask=(x&1)<<11|(x>>1)<<10|y<<12
        T[x,y]={sum(W[e] for e in M)+y.bit_count() for M in matchings(W,A,16383^mask)}
    return T

def ring(n,T):
    R={(i,j):({0} if i==j else set()) for i,j in T}
    for _ in range(n):
        R={(i,j):{a+b for t in range(4) for a in R[i,t] for b in T[t,j]} for i,j in T}
    out=set().union(*(R[i,i] for i in range(4)))
    assert out.issuperset(range(0,4*n+1,2))
    assert min(k for k in out if k%2)>=n and 3*n in out and n-2 not in out
    return out

def direct(n):
    W,A=graph(n)
    @lru_cache(None)
    def solve(S):
        if not S:return 1
        i=(S&-S).bit_length()-1
        m=0
        for j in A[i]:
            if S>>j&1:m |= solve(S^1<<i^1<<j)<<W[i,j]
        return m
    x=solve((1<<(14*n))-1)
    return {j for j in range(x.bit_length()) if x>>j&1}

if __name__=='__main__':
    T=matrix()
    for n in (3,5,7,9,11,15,21,81,101,301,501):
        sols=ring(n,T)
        if n<=21: assert sols==direct(n)
        print(n,len(sols),min(k for k in sols if k%2),max(sols), 'gap',n-2,flush=True)
