from ultra_check_47_common import *
from pathlib import Path
from fractions import Fraction
from itertools import permutations
import ctypes as c
from math import lcm
def perfect_local(E,n,excl):
    V=[i for i in range(n) if i not in excl]
    J=[i for i,(a,b) in enumerate(E) if a in V and b in V]
    L=[(V.index(E[i][0]),V.index(E[i][1])) for i in J]
    return [mask(J[t] for t in bits(q)) for q in pms(len(V),L)]
def glue(A,X,a,B,Y,b):
    # A,B are the two graphs without distinguished links X,Y.
    # X,Y are primary endpoint pairs, a,b are the two secondary pairs in A,B.
    n=1+max(map(max,A))
    h=1+max(map(max,B))
    E=list(A)+[(n+u,n+v) for u,v in B]+[(u,n+v) for u,v in zip(X+a,b+Y)]
    m=len(E);P=pms(n+h,E)
    no=[p for p in P if p>>(m-4)==0]
    ap=[p for p in P if p>>(m-4)==3]
    bp=[p for p in P if p>>(m-4)==12]
    if not ap or not bp:return
    A0=perfect_local(A,n,[]);B0=perfect_local(B,h,[])
    A1=perfect_local(A,n,a);B1=perfect_local(B,h,b)
    U=mask(range(len(A)))|(3<<(m-4));V=mask(range(len(B)))<<len(A)|(12<<(m-4))
    # Multiplicities internal to P blocks may equal 2 if subdivided.
    def counts(G,N,L):
        Q=perfect_local(G,N,[])+perfect_local(G,N,L)
        c=[sum(p>>i&1 for p in Q) for i in range(len(G))]
        assert len(Q)==6 and all(t in (2,4) for t in c)
        return [t//2 for t in c]
    ta=counts(A,n,X);tb=counts(B,h,Y)
    t1=ta+[0]*len(B)+[1,1,0,0];t2=[0]*len(A)+tb+[0,0,1,1]
    # PM choices when no port is taken may be varied, but for the LP use
    # any cheapest two identical copies. For examining J these can be added.
    def alt(t,P0,P1,shift):
        for y in P1:
            T=[x+z for x,z in zip(t,row(y<<shift,m))]
            for x in P0:
                W=[a+2*b for a,b in zip(T,row(x<<shift,m))]
                yield W
    return E,P,no,ap,bp,list(alt(t1,B0,B1,len(A))),list(alt(t2,A0,A1,0))
def LP(P,T,Q,s):
    m=len(T[0])
    if not Q:return
    lib=c.CDLL(str(Path(__file__).with_name('ultra_check_47_lp.dylib').resolve())).search
    x=(c.c_double*m)();ans=c.c_int()
    Z=sum(T,[])
    rc=lib(m,len(P),(c.c_uint64*len(P))(*P),len(T),(c.c_int*len(Z))(*Z),len(Q),(c.c_uint64*len(Q))(*Q),c.byref(ans),x)
    s['searched']+=len(Q)
    if rc<0:s['numeric']-=rc
    if rc==1:
        q=Q[ans.value]
        w=[Fraction(v).limit_denominator(5000) for v in x]
        m0=lcm(*(v.denominator for v in w))
        w=[int(v*m0) for v in w]
        prs=[sum(w[j] for j in bits(p)) for p in P]
        g=min((z for p,z in zip(P,prs) if (p&q).bit_count()%2),default=None)
        if min(prs)>=0 and (g is None or g>max(dot(b,w) for b in T)):return q,w,prs,g
        s['residual']+=1
def parity(T):return mask(i for i,x in enumerate(T) if x%2)
def test(spec,s):
    z=glue(*spec)
    if z is None:return
    E,P,no,ap,bp,aa,bb=z;m=len(E)
    # Every PM covering only zero ports or both primary wires on one side can
    # be used inside some choice of six. Keep only choices whose columns
    # must be even for the selected two witnesses.
    s['graphs']+=1
    for a,b in product(aa,bb):
        if len(rank(list(P)+[parity(a),parity(b)]))!=len(rank(P)):s['badspan']+=1;continue
        A,B=parity(a),parity(b)
        # Only the six used in the explicit decompositions need to be even.
        def subs(T,C):
            U=mask(i for i,t in enumerate(T) if t)
            return [x for x in C if not x&~U]
        N=subs(a,no+ap)+subs(b,no+bp)
        if len(N)!=12:continue
        Q=functionals(m,P,[(p,0) for p in N]+[(A,1),(B,1)])
        s['sets']+=1
        if not Q:continue
        found=LP(P,[a,b],Q,s)
        if found:
            print('candidate',spec,E,P,a,b,found,flush=True);return True
if __name__=='__main__':
    s=Counter()
    X=pet()[0];G=pet()[1:]
    for a,b in product([(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(3,5),(3,7),(3,8),(3,9)],repeat=2):
        for v in (a,a[::-1]):
            if test((G,X,v,G,X,b),s):quit()
    print(s)
