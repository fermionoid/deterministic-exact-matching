from tropical_arcs import *
class Strong(Wick):
 def __init__(self,n,sign=True,track=False):
    super().__init__(n)
    F,S=self.F,self.S
    self.S=S=z.Solver()
    S.add(*superfix(self))
    self.track=track
    self.sign=sign
    self.T={(v,p):z.Bool("s%d_%d"%(v,p)) for v,p in F}
    self.E=[(e,0,0) for e in self.X]+[(e,r,1) for e,r in zip(self.Y,self.Yp)]
    self.edge={}
    S.add(*[F[v,0]!=F[v,1] for v,p in F if not p])
    S.add(self.T[0,0]==False)
    for v,p in F:
        for t,b,w in self.E:
            a=t&v==t
            key=v,p,t
            if a:
                i,j=bits(t)
                cmp=F[v,p]==F[v^t,p^b]+w
                h=z.Bool('e%d_%d_%d'%key)
                S.add(h==cmp)
                if sign:S.add(z.Implies(h,self.T[v,p]==z.Xor(self.T[v^t,p^b],z.BoolVal(pc((v>>(i+1))&((1<<(j-i-1))-1))%2==1))))
                self.edge[key]=h
            else:self.edge[key]=z.BoolVal(False)
 def sums(self,key,n=4):
    u,mask,r=key;S,F,T=self.S,self.F,self.T
    A=[]
    for x in range(1<<n):
        if x&1 or pc(x)%2!=pc(u)%2:continue
        a=u|sum(v for j,v in enumerate(singles(mask)) if x>>j&1);b=a^mask
        A.append((a,b))
    m=z.Real('mm%d_%d_%d'%key)
    M={}
    signs={}
    for a,b in A:
        for p in (0,1):
            y=F[a,p]+F[b,p^r]
            S.add(m<=y)
            v=z.Bool('best%d_%d_%d_%d'%(a,b,p,r))
            S.add(v==(m==y))
            M[a,p]=v
            if self.sign and n==4:
                # x exponents on 4 ordered coordinates, excluding the first index.
                k=[j for j,t in enumerate(singles(mask)) if a&t]
                # general Wick coefficient for partition with first index on b side:
                # take odd I = u if u odd, else u plus first; expand in increasing order.
                j=k[0] if len(k)==1 else (next(j for j in range(4) if j not in k) if len(k)==3 else (next(j for j in range(1,4) if j not in k) if len(k)==2 else 0))
                signs[a,p]=z.Xor(z.Xor(T[a,p],T[b,p^r]),z.BoolVal(j%2==1))
    for x,y in combinations(signs,2):
        S.add(z.Implies(z.And(M[x],M[y]),z.Xor(signs[x],signs[y])==(x[0]!=y[0])))
    flags=[z.Or(M[a,0],M[a,1]) for a,b in A]
    size=1<<(n//2-1)
    S.add(z.AtMost(*flags,size),z.AtLeast(*flags,size))
    # Same number of label allocations on every minimizing unlabelled partition.
    mult=z.Bool('multi%d_%d_%d'%key)
    for a,b in A:
        S.add(z.Implies(z.Or(M[a,0],M[a,1]),mult==z.And(M[a,0],M[a,1])))
    if self.track:
        for t,_,_ in self.E:
            if (u|mask)&t!=t:continue
            i,j=z.Bools('wi%d_%d_%d_%d wj%d_%d_%d_%d'%(key+(t,)+key+(t,)))
            for (a,p),v in M.items():
                s=self.edge[a,p,t];h=self.edge[a^mask,p^r,t]
                S.add(z.Implies(v,z.And(z.Or(s,h)==i,z.And(s,h)==j)))
    if n>4:
        for a,b in A:
            for i in singles(mask):
                S.add(z.Implies(z.Or(M[a,0],M[a,1]),z.Or(*[M[(b if (i^j)&(mask&-mask) else a)^i^j,p] for j in singles(mask^i) for p in (0,1)])))
 def group(self,n):
    for mask in range(self.D+1):
        if pc(mask)!=n:continue
        sub=self.D^mask
        u=sub
        while True:
            for r in range(2):self.sums((u,mask,r),n)
            if not u:break
            u=(u-1)&sub
def superfix(self):
 W=object.__new__(Wick);Wick.__init__(W,self.n)
 return W.S.assertions()
if __name__=='__main__':
 from sys import argv
 W=Strong(3,sign='nosign' not in argv,track='edge' in argv)
 W.all3();W.group(4)
 if 'six' in argv:W.group(6);W.six()
 W.check(True,120000)
