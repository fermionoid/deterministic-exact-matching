"""Independent low cut-rank decomposition by a bounded basis and minimizing a submodular cut."""
from itertools import combinations
from collections import Counter
from random import Random
from functools import lru_cache

def indices(S):
    while S:
        d=S&-S
        yield d.bit_length()-1
        S^=d

def all_sub(S):
    A=S
    while True:
        yield A
        if not A:return
        A=(A-1)&S

class Cut:
    def __init__(self,n,E):
        self.n=n
        self.F=(1<<n)-1
        self.rows=[0]*n
        self.tests=0
        for u,v in E:
            self.rows[u]|=1<<v
            self.rows[v]|=1<<u
        self.rank=lru_cache(None)(lambda S:len(self.basis(S)))
    def basis(self,S):
        b={};chosen=[]
        for i in indices(S):
            x=self.rows[i]&~S
            while x:
                p=x&-x
                if p not in b:
                    b[p]=x;chosen.append(i);break
                x^=b[p]
        return chosen
    def exact(self):
        @lru_cache(None)
        def f(S):
            if S.bit_count()<=1:return self.rank(S)
            best=self.n
            for A in all_sub(S):
                if A and A<S:best=min(best,max(f(A),f(S^A)))
            return max(best,self.rank(S))
        return f(self.F)
    def minimize(self,L,R):
        U=self.F^(L|R)
        free=list(indices(U))
        n=max(1,len(free))
        x=[0]*self.n
        best=(self.rank(L),L)
        for _ in range(n*n+1):
            A=L
            cur=self.rank(A)
            g={}
            for i in sorted(free,key=lambda i:-x[i]):
                A|=1<<i
                v=self.rank(A)
                g[i]=v-cur
                assert -1<=g[i]<=1
                cur=v
                best=min(best,(cur,A))
            for i in free:
                x[i]=max(0,min(n,x[i]-g[i]))
        if U.bit_count()<=11:
            assert best[0]==min(self.rank(L|T) for T in all_sub(U))
        self.tests+=1
        return best
    def solve(self,k):
        def rec(S):
            assert self.rank(S)<=3*k+1
            if S.bit_count()==1:return next(indices(S))
            if self.rank(S)<=3*k:
                T=S&-S
            else:
                W=sum(1<<i for i in self.basis(self.F^S))
                assert W.bit_count()==3*k+1
                for L in all_sub(W):
                    if k+1<=L.bit_count()<=2*k:
                        v,A=self.minimize(L,W^L)
                        if v<=k:
                            T=S&A
                            assert T and T!=S
                            assert max(self.rank(T),self.rank(S^T))<=3*k
                            break
                else:raise ValueError('guess failed')
            return rec(T),rec(S^T)
        return rec(self.F)

if __name__=='__main__':
    rng=Random(8002)
    graphs=0
    sm=0
    for n in range(2,10):
        for _ in range(12):
            E=[e for e in combinations(range(n),2) if rng.random()<.42]
            A=Cut(n,E)
            A.solve(max(1,A.exact()))
            for _ in range(5):
                L=rng.getrandbits(n)
                R=rng.getrandbits(n)&~L
                A.minimize(L,R)
            graphs+=1
            sm+=A.tests
    print('graphs with exact width',graphs,'minimizations checked',sm)
    for n in [8,12,18]:
        A=Cut(n,[(i,i+n//2) for i in range(n//2)])
        H=A.solve(1)
        print('width-one matching',n,'minimizations',A.tests,'tree',H)
