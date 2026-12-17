"""Six-cycle barrier case. Tropical pairing on two sides of a four-cut."""
from tropical_arcs import *
from strong_wick import Strong
def parts(n,name,d,S,track=False):
    W=object.__new__(Strong)
    W.n=n;W.N=N=2*n;W.D=D=(1<<N)-1;W.S=S
    W.F=F={(i,p):z.Real(f'{name}_{i}_{p}') for i in range(D+1) if pc(i)%2==0 for p in (0,1)}
    x=1<<(N-2)
    W.edge={}
    W.T=T={(i,p):z.Bool(f't{name}_{i}_{p}') for i,p in F}
    W.track=track;W.sign=False
    W.E=d
    S.add(F[0,0]==0,F[3,0]==0,F[0,1]>0)
    for v,p in F:
        if not p:S.add(F[v,0]!=F[v,1])
        for t,b,w in W.E:
            key=v,p,t
            if t&v==0:
                cmp=F[v,p]==F[v^t,p^b]+w
                S.add(F[v,p]<=F[v^t,p^b]+w)
                W.edge[key]=cmp
            else:
                W.edge[key]=z.BoolVal(False)
    # Direct edges can be inserted with both endpoints in the deletions.
    # Different names for auxiliary variables of different subgraphs.
    return W
def go(fast=True,six=False,show=False,eq=False,sign=False):
    S=z.Solver()
    # bits on left a0,b0,x,w right a1 b1 a2 b2 X W
    L=parts(2,'u',[(3,0,0)],S)
    V=parts(3,'v',[(3,0,0),(12,0,0),(6,1,1)],S)
    A=L.F;B=V.F
    S.add(B[15,0]==0,B[12,0]==0,B[9,1]==1)
    # PM represented by a crossing choice, 4 and 16 are XORed away for f defaults
    for i in range(16):
        if pc(i)%2:continue
        j=(8 if i&1 else 0)+(1 if i&2 else 0)+4*(i&12)
        for p,q in product(range(2),repeat=2):
            d=pc(i&3)
            v=A[i,p]+B[j,q]+d
            if i==0 and p==q==0 or i==3 and p==0 and q==1:continue
            S.add(v>3*((p+q+d)%2))
    # deficits M0,M2,M1. Gauge makes U_a,U_w label 0 & price 0 exactly
    S.add(A[5,0]==0,A[12,0]==0,B[18,1]<1,B[57,1]<1)
    S.add(z.Or(A[6,0]+B[20,1]<1,A[6,1]+B[20,0]<1))
    # Reduce the chosen routes against F. Assume the A1 route goes across f.
    def cp(F,r,s,p):return z.If(F[r,0]+F[s,p]<F[r,1]+F[s,1^p],F[r,0]+F[s,p],F[r,1]+F[s,1^p])
    S.add(cp(A,6,9,0)<=0)
    S.add(cp(B,27,45,1)<=B[57,1])
    S.add(cp(B,23,9,1)<=B[18,1])
    S.add(z.Or(*[z.And(A[6,p]+B[20,p^1]<1,cp(B,30,5,p^1)<=B[20,p^1]) for p in range(2)]))
    S.add(cp(B,17,58,0)<=B[18,1]+B[57,1])
    for p in range(2):
        S.add(z.Implies(A[6,p]+B[20,p^1]<1,cp(B,53,24,p)<=B[20,p^1]+B[57,1]))
    # extend 4-terminal minimum decomposition (distinct aux names for L)
    if eq:
        S.add(A[6,0]+B[20,1]<1)
    for r in (0,1):
        a,b,c,d=[A[i,0]+A[i^15,r] for i in (0,3,5,6)]
        aa=[z.If(A[i,0]+A[i^15,r]<A[i,1]+A[i^15,1^r],A[i,0]+A[i^15,r],A[i,1]+A[i^15,1^r]) for i in (0,3,5,6)]
        lmin=z.Real('l%d'%r)
        S.add(*[k>=lmin for k in aa],z.AtLeast(*[k==lmin for k in aa],2),z.AtMost(*[k==lmin for k in aa],2))
    if fast:
        for (v,p),(u,q) in combinations(B,2):
            diff=v^u
            if pc(diff) not in [4,6]:continue
            for t in singles(diff):
                S.add(z.Or(*[B[v^t^h,b]+B[u^t^h,b^p^q]<=B[v,p]+B[u,q] for h in singles(diff^t) for b in (0,1)]))
    else:
        V.track=True
        V.group(4)
        if six:V.six();V.group(6)
    S.set(timeout=120000)
    t=time();res=S.check()
    print(res,'variables',len(S.assertions()),time()-t)
    if res==z.sat and show:
        m=S.model()
        for F in (A,B):
            for i,p in F:
                if p:continue
                print(i,''.join(str(j) for j in bits(i)),m[F[i,0]],m[F[i,1]])
    return S,A,B
if __name__=='__main__':
 from sys import argv
 go('slow' not in argv,'six' in argv,'show' in argv,'eq' in argv)
