"""Combinatorial failure rectangles for double-hole intervals."""
from functools import lru_cache

def rules(n):
    def arc(i,l):return tuple(x%n for x in range(i,i+l))
    for i in range(n):
        for k in range(1,n-1):
            for j in range(i+k+1,i+n):
                for l in range(1,i+n-j+1):
                    yield (arc(i,k),arc(j,l))

def conflict(n,r,s):
    # A,B,C,D in the cyclic order Y of r, Y of s, X of r, X of s.
    for (A,C),(B,D) in [(r,s),(s,r)]:
        a0=2*A[0]+1
        B0=(2*B[0]+1-a0)%(2*n)
        C0=(2*C[0]-a0)%(2*n)
        D0=(2*D[0]-a0)%(2*n)
        if 2*len(A)-2<B0 and B0+2*len(B)-2<C0 and C0+2*len(C)-2<D0 and D0+2*len(D)-2<2*n:return True
    return False

def kills(n,r,i,l):
    S,T=r
    return all((x-i)%n<l-1 for x in S) and all((x-i)%n>=l for x in T)

def bits(x):
    while x:
        y=x&-x;x^=y
        yield y.bit_length()-1

class RuleDFS:
    def __init__(self,n,C=False):
        self.n=n;self.C=C
        self.R=R=list(rules(n))
        self.order=sorted(range(len(R)),key=lambda j:len(R[j][0])+len(R[j][1]))
        self.kill={(i,l):sum(1<<j for j,r in enumerate(R) if kills(n,r,i,l))
                   for i in range(n) for l in range(2,n+1)}
        self.cross=[sum(1<<j for j,s in enumerate(R) if conflict(n,r,s)) for r in R]
        self.all=(1<<len(R))-1
        self.calls=0

    def tree(self,A,B):
        n=self.n
        if A==0:return self.all
        C=self.C
        T=[[0]*n for i in range(n+1)]
        for l in range(2,n+1):
            for i in range(n):
                t=self.kill[i,l]
                if A&t:
                    T[l][i]=None
                    continue
                best=None
                for k in range(1,l):
                    u=T[k][i]
                    if u is None:continue
                    for j in (range(1,k+1) if C else (k,)):
                        v=T[l-j][(i+j)%n]
                        if v is None:continue
                        z=u|v|(t&B)
                        if best is None or bin(z).count('1')<bin(best).count('1'):best=z
                T[l][i]=best
        ans=[x for x in T[n] if x is not None]
        return min(ans,key=lambda y:bin(y).count('1')) if ans else None

    def rec(self,A,B):
        self.calls+=1
        P=self.tree(A,B)
        if P is None:return [self.R[j] for j in bits(A)]
        if not P:return
        for j in bits(P):
            if A==0 and self.R[j][0][0]!=0:continue
            B^=1<<j
            ans=self.rec(A|1<<j,B&~self.cross[j])
            if ans:return ans
    def solve(self):return self.rec(0,self.all)
if __name__=='__main__':
    from sys import argv
    for n in range(3,11):
        S=RuleDFS(n,len(argv)>1)
        ans=S.solve()
        print(n,S.calls,ans,flush=True)
        if ans:break
