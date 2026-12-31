"""Integer simplex and parity branching for strict price systems."""
from ultra_check_51_faces import *

def pure_feasible(H):
    # -h*x+t<=0, t<=1; nonnegative split variables for x. Maximize t.
    # Each constraint row L means sum L[j]x[j] <= L[-1] minus its basic variable times d.
    d=len(H[0])
    M=[[-x for x in h]+list(h)+[1,0] for h in H]+[[0]*(2*d)+[1,1],[0]*(2*d)+[-1,0]]
    W=2*d+1
    N=list(range(W));B=list(range(W,W+len(M)-1))
    den=1
    while True:
        if M[-1][-1]>0:
            sol=[0]*W
            for r,b in enumerate(B):
                if b<W:sol[b]=M[r][-1]
            x=tuple(sol[i]-sol[i+d] for i in range(d))
            assert all(sum(a*b for a,b in zip(x,h))>0 for h in H)
            return x
        e=min((j for j,z in enumerate(M[-1][:-1]) if z<0),key=N.__getitem__,default=None)
        if e is None:
            # Check an explicit Gordan certificate in the original coordinates.
            y=[(j-W,M[-1][i]) for i,j in enumerate(N) if W<=j<W+len(H) and M[-1][i]]
            assert y and min(c for j,c in y)>0
            assert all(sum(c*H[j][a] for j,c in y)==0 for a in range(d))
            return None
        u=-1
        for r in range(len(B)):
            if M[r][e]<=0:continue
            if u==-1 or (M[r][-1]*M[u][e],B[r])<(M[u][-1]*M[r][e],B[u]):u=r
        assert u>=0
        row=M[u];p=row[e]
        for i,z in enumerate(M):
            if i==u:continue
            c=z[e]
            if c:
                w=[(a*p-c*b)//den for a,b in zip(z,row)]
                w[e]=-c
                M[i]=w
            elif p!=den:M[i]=[v*p//den for v in z]
        row[e]=den
        den=p
        N[e],B[u]=B[u],N[e]

feasible=pure_feasible
def accelerate():
    global feasible
    from ctypes import CDLL,c_int64
    from array import array
    lib=CDLL('./ultra_check_51_native.dylib')
    def fast(H):
        d=len(H[0])
        assert all(len(x)==d and min(x)>=-100 and max(x)<=100 for x in H)
        h=array("q")
        for x in H:h.extend(x)
        r=(c_int64*d)()
        z=lib.strict(len(H),d,(c_int64*len(h)).from_buffer(h),r)
        if z<0:return pure_feasible(H)
        if z:return tuple(r)
        return None
    feasible=fast

def red(B,x):
    while x>=2:
        j=x.bit_length()-1
        if j not in B:break
        x^=B[j]
    return x
def price(n,q,E,X,Y,J,parity,drop=0):
    # X,Y are masks including common edges, J is [(P,Q)].
    R=[M for M in rows(E,q) if M not in (X,Y)]
    E0=list(bits(((1<<len(E))-1)&~(X|Y)))
    def vec(M):return (int((M&Y&~X).bit_count()),)+tuple(M>>j&1 for j in E0)
    def dif(a,b):return tuple(x-y for x,y in zip(a,b))
    g=vec(Y)
    D={M:vec(M) for M in R}
    H=[g]+[dif(dif(vec(P),vec(Q)),g) if drop>>i&1 else dif(vec(P),vec(Q)) for i,(P,Q) in enumerate(J)]
    def solve(B,depth=0):
        F=[dif(v,g) if red(B,M<<1)==1 else v for M,v in D.items()]
        z=feasible(H+F)
        if z is None:return None
        def c(M):return sum(y*x for x,y in zip(z,D[M] if M in D else vec(M)))
        T=B.copy()
        choice=None
        for M in sorted(R,key=c):
            if c(M)>c(Y):break
            if red(B,M<<1)>=2 and choice is None:choice=M
            if not add(T,M<<1):
                assert choice is not None
                for p in (1,0):
                    U=B.copy()
                    assert add(U,(choice<<1)|p)
                    ans=solve(U,depth+1)
                    if ans:return ans
                return None
        L=0
        for i in sorted(T):
            if ((T[i]&1)^((T[i]&L).bit_count()&1)):L|=1<<i
        L>>=1
        assert (X&L).bit_count()%2==0 and (Y&L).bit_count()%2==1
        assert all(c(M)>c(Y)*((M&L).bit_count()%2) for M in R)
        assert all(c(P)-c(Y)*(drop>>i&1)>c(Q) and ((P^Q)&L).bit_count()%2==(drop>>i&1) for i,(P,Q) in enumerate(J))
        return [c(1<<j) for j in range(len(E))],L
    return solve(parity)
def graph(Q,same,drop=0):
    q=len(Q[0][0])//2
    E=[(i,i+1) for i in range(0,2*q,2)]+[(a(i),b(i+1)) for i in range(3)]
    B={}
    for j in range(q+3):add(B,2<<j|int(j>=q))
    A=[]
    F=((1<<q)-1)^7
    J=[]
    for i in range(len(Q)):
        g=[]
        for P in Q[i][:2]:
            w=[]
            for j,x in enumerate(P):
                if j>=x:continue
                if j>=6 and j^1==x:w.append(j//2)
                else:w.append(len(E));E.append((j,x))
            g.append(sum(1<<j for j in w))
        assert add(B,(g[0]^g[1])<<1|(1^(drop>>i&1)))
        A.append(g[0])
        J.append((F|(1<<((i+2)%3))|(1<<(q+(i+1)%3)),g[0]^g[1]^F))
    for i in range(1,len(Q)):assert add(B,(A[0]^A[i])<<1|int(i==1 and not same))
    return (3,q,E,(1<<q)-1,F|(7<<q),J,B)
