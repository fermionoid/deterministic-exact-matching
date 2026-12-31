"""Exact exhaustive matching DP and interval tests. No third-party dependencies."""
from functools import lru_cache


def bits(v):
    while v:
        a=v&-v
        yield a.bit_length()-1
        v ^= a


class Graph:
    def __init__(self,N,edges):
        self.N=N
        self.U=(1<<N)-1
        self.edges=list(edges)
        self.m=len(edges)
        self.adj=[[] for _ in range(N)]
        self.mask=[]
        self.w=[]
        self.p=[]
        self.red=0
        for e,(u,v,w,p) in enumerate(edges):
            assert u!=v and 0<=u<N and 0<=v<N and p in (0,1)
            self.adj[u].append((v,e))
            self.adj[v].append((u,e))
            self.mask.append(1<<u|1<<v)
            self.w.append((w<<self.m)+(1<<e))
            self.p.append(p)
            self.red|=p<<e
        def opts(U):
            if not U:return 0,None
            u=(U&-U).bit_length()-1
            r=[None,None]
            for v,e in self.adj[u]:
                if (U>>v)&1:
                    for b,d in enumerate(self.opts(U^self.mask[e])):
                        if d is None: continue
                        c=d+self.w[e]
                        t=b^self.p[e]
                        if r[t] is None or c<r[t]:r[t]=c
            return tuple(r)
        self.opts=lru_cache(None)(opts)

    def cost(self,F):
        return sum(self.w[i] for i in bits(F))

    def parity(self,F):
        return bin(self.red&F).count('1')%2

    def matching(self,c):
        return c&((1<<self.m)-1)

    def status(self):
        vals=self.opts(self.U)
        if None in vals:return
        x,y=map(self.matching,sorted(vals))
        X=[];Y=[];A=[];B=[]
        adj={}
        for e in bits(x^y):
            for v in self.edges[e][:2]:adj[v,(x>>e)&1]=e
        start=v=min(u for u,p in adj)
        while True:
            A.append(v)
            i=adj[v,1]
            X.append(i)
            v=(self.mask[i]^1<<v).bit_length()-1
            B.append(v)
            j=adj[v,0]
            Y.append(j)
            v=(self.mask[j]^1<<v).bit_length()-1
            if v==start:break
        n=len(X)
        assert len(adj)==4*n
        D=[0]*n;Q=[0]*n
        for a in range(n):
            M=x
            for l in range(1,n+1):
                j=(a+l-1)%n
                M ^= 1<<X[j]
                if l>1:M^=1<<Y[j-1]
                costs=self.opts(self.U^1<<A[a]^1<<B[j])
                c=costs[self.parity(M)]
                if self.matching(c)==M:
                    Q[a]|=1<<(l-1)
                    if min(v for v in costs if v is not None)==c:D[a]|=1<<(l-1)
            assert Q[a]>>(n-1) and D[a]&1
        return n,A,B,X,Y,Q,D


def trees(Q,D):
    n=len(Q)
    R=[[0]*n for _ in range(3)]
    for l in range(1,n+1):
        w=1<<(l-1)
        for i in range(n):
            if not Q[i]&w:continue
            for t,T in enumerate(R):
                if l==1 or (t and D[i]&w):
                    T[i]|=w
                    continue
                for h in range(1,l):
                    if (T[i]&(1<<(h-1) if t<2 else (w-1)^((1<<(h-1))-1))) and T[(i+h)%n]>>(l-h-1)&1:
                        T[i]|=w
                        break
    return tuple(any(v>>(n-1) for v in T) for T in R),R


def show(G):
    s=G.status()
    if not s:return
    n,A,B,X,Y,Q,D=s
    yes,T=trees(Q,D)
    print('X,Y cycle',X,Y,'a,b',A,B,'roots',yes)
    for i in range(n):
        print(i,''.join('D' if D[i]>>j&1 else 'C' if T[2][i]>>j&1 else '+' if Q[i]>>j&1 else '.' for j in range(n)))
    return yes
