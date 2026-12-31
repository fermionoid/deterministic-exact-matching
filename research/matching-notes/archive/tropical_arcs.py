"""Labelled tropical Wick exchange relaxation projected to marked terminals."""
import z3 as z
from itertools import combinations,product
from cycle_span import bits,pc
from time import time
def singles(x):
 for j in bits(x):yield 1<<j
def pairs(x):
 if not x:yield ();return
 a=x&-x
 for b in singles(x^a):
    for rest in pairs(x^a^b):yield (a^b,)+rest
class Wick:
 def __init__(self,n):
    self.n=n;self.N=N=2*n;self.D=D=(1<<N)-1
    self.F=F={(v,p):z.Real('f%d_%d'%(v,p)) for v in range(D+1) if pc(v)%2==0 for p in (0,1)}
    self.S=S=z.SolverFor('QF_LRA')
    self.X=X=[3<<(2*i) for i in range(n)]
    self.Y=Y=[(2<<(2*i))|(1<<((2*i+2)%N)) for i in range(n)]
    self.Yp=Yp=[n%2 or int(j==n-1) for j in range(n)]
    S.add(F[0,0]==0,F[D,0]==0,F[D,1]==n)
    for v,p in F:
        for t,b,w in [(e,0,0) for e in X]+[(e,r,1) for e,r in zip(Y,Yp)]:
            if v&t==0:S.add(F[v|t,p^b]<=F[v,p]+w)
 def answer(self,i,l):
    n,D,F,Y=self.n,self.D,self.F,self.Y
    a=1<<(2*i);b=2<<((2*(i+l-1))%(2*n))
    return F[D^a^b,sum(self.Yp[k%n] for k in range(i,i+l-1))%2]
 def bad(self,i,l):
    return self.answer(i,l)<l-1
 def all3(self):
    for i in range(3):self.S.add(self.bad(i,2))
 def fail(self,C=False):
    B={}
    n=self.n
    for l in range(1,n+1):
        for i in range(n):
            B[i,l]=z.Bool('bad%d_%d'%(i,l))
            U=[z.Or(B[i,k],B[(i+j)%n,l-j]) for k in range(1,l) for j in (range(1,k+1) if C else [k])]
            self.S.add(B[i,l]==(z.Or(self.bad(i,l),z.And(*U)) if l>1 else z.BoolVal(False)))
    self.S.add(*[B[i,n] for i in range(n)])
 def four(self,strong=False):
    F,S=self.F,self.S
    visited=set()
    for (a,p),(b,q) in combinations(F,2):
        mask=a^b
        if pc(mask)!=4:continue
        key=a&b,mask,p^q
        if key in visited:continue
        visited.add(key)
        J=[v for v,t in F if t==0 and v&~mask==key[0] and v<(v^mask)]
        A=[[F[v,r]+F[v^mask,p^q^r] for r in range(2)] for v in J]
        m=z.Real('m%d'%len(visited))
        S.add(*[m<=y for row in A for y in row])
        flags=[z.Or(*[v==m for v in row]) for row in A]
        S.add(z.AtLeast(*flags,2))
        if strong:S.add(z.AtMost(*flags,2))
 def six(self,strict=False):
    F,S=self.F,self.S
    for (a,p),(b,q) in combinations(F,2):
        mask=a^b
        if pc(mask)!=6:continue
        x=F[a,p]+F[b,q]
        for i in singles(mask):
            S.add(z.Or(*[F[a^i^j,r]+F[b^i^j,r^p^q]<=x for j in singles(mask^i) for r in (0,1)]))
 def check(self,show=False,timeout=20000):
    S=self.S
    print('constraints',len(S.assertions()),flush=True)
    S.set(timeout=timeout)
    t=time();ans=S.check();print(ans,time()-t,flush=True)
    if ans==z.sat and show:
        M=S.model()
        for v,p in self.F:
            if not p:print(''.join(str(i) for i in bits(v)),M[self.F[v,0]],M[self.F[v,1]])
    return ans
if __name__=='__main__':
 W=Wick(3);W.all3();W.four();q=W.check()
 if q==z.sat:W.six();W.check(True)
