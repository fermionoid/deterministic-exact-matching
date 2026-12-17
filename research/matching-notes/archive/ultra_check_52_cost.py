"""Strict cost feasibility on one lifted graph. Integer pivots plus certificates."""
from ultra_check_52_lift import XX,YY
def check(H):
    # Gordan feasibility for a list of integer homogeneous strict inequalities.
    m,d=len(H),len(H[0])
    N=list(range(2*d+1));B=list(range(2*d+1,2*d+2+m))
    A=[list(h)+[-x for x in h]+[1,0] for h in H]
    A += [[0]*(2*d)+[1,1],[0]*(2*d)+[-1,0]]
    D=1
    while True:
        if A[-1][-1]>0:
            w=[0]*d
            for i,j in enumerate(B):
                if j<2*d:w[j%d]+=A[i][-1]*(-1 if j<d else 1)
            assert all(sum(x*y for x,y in zip(h,w))>0 for h in H)
            return w
        j=min((j for j,n in enumerate(N) if A[-1][j]<0),key=lambda j:N[j],default=None)
        if j is None:
            T=[(n-2*d-1,A[-1][j]) for j,n in enumerate(N) if 2*d<n<2*d+m+1 and A[-1][j]]
            assert T and min(b for a,b in T)>0 and all(sum(b*H[a][i] for a,b in T)==0 for i in range(d))
            return None
        u=None
        for i in range(m+1):
            if A[i][j]>0 and (u is None or (A[i][-1]*A[u][j],B[i])<(A[u][-1]*A[i][j],B[u])):u=i
        assert u is not None
        R=A[u];p=R[j]
        for i,Q in enumerate(A):
            if u==i:continue
            s=Q[j]
            if not s and D==p:continue
            A[i]=[(p*x-s*y)//D for x,y in zip(Q,R)]
            A[i][j]=-s
        N[j],B[u]=B[u],N[j]
        D,R[j]=p,D
def match(V,E):
    if not V:yield frozenset();return
    a=min(V)
    for j,(x,y) in enumerate(E):
        if x==a and y in V:
            for m in match(V-{x,y},E):yield m|{j}
def mask(S):return sum(2<<j for j in S)
def red(D,x):
    while x>=2:
        j=x.bit_length()-1
        if j not in D:break
        x^=D[j]
    return x
def fix(D,x):
    r=red(D,x)
    if r>1:D[r.bit_length()-1]=r
    return r!=1
def model(V,F,Z):
    E=XX+F+YY+sorted(set(sum(Z,()))-set(F))
    assert len(set(E))==len(E) and all(x<y for x,y in E)
    def row(P):return frozenset(E.index(e) for e in P)
    X,Y=row(XX+F),row(YY+F)
    return E,X,Y,list(map(row,Z))
def solve(V,F,Z,mode='sum',budget=None):
    E,X,Y,Q=model(V,F,Z)
    D={}
    for i in X|Y:fix(D,mask([i])|int(i not in X))
    for M in Q:
        if not fix(D,mask(M)|1):return
    core=len(X|Y)
    def vec(P):return (len((Y-X)&P),)+tuple(int(j in P) for j in range(core,len(E)))
    def sub(a,b):return tuple(x-y for x,y in zip(a,b))
    R={M:vec(M) for M in match(V,E) if M not in (X,Y)}
    g=vec(Y)
    H=[g]
    if mode=='sum':H.append(sub(g,tuple(map(sum,zip(*map(vec,Q))))))
    elif mode=='strict':H.extend(sub((1,)+g[1:],vec(M)) for M in Q)
    elif isinstance(mode,tuple):
        H.extend(sub((1,)+g[1:],vec(Q[i])) for i in mode if i<3)
    elif mode=='each':H.extend(sub(g,vec(M)) for M in Q)
    if mode=='sum' or (isinstance(mode,tuple) and len(mode)>=3):
        # A face row must be even: a necessary test from the binary row theorem.
        D0=D
        supp=set(X)|set().union(*Q)
        tight=[]
        for z in range(len(XX+F)):
            for u in range(1<<(len(XX+F)-1)):
                W={ (XX+F)[z][0] }
                for j,edge in enumerate(XX+F):
                    if z!=j and (u>>(j-(j>z)))&1:W.update(edge)
                D={j for j,(s,t) in enumerate(E) if (s in W)!=(t in W)}
                h=sum(len(D&M) for M in Q)+sum(j<3 for j in D)
                assert h>=3
                if h==3:tight.append(D)
        D=D0
        for M in R:
            if M<=supp and all(len(M&h)==1 for h in tight):
                if not fix(D0,mask(M)):return
    if budget:
        a,b=budget
        H.append(tuple(a*x-b*sum(z) for x,z in zip(g,zip(*map(vec,Q)))))
    def branch(B):
        w=check(H+[sub(v,g) if red(B,mask(M))==1 else v for M,v in R.items()])
        if w is None:return
        c=[0 if j in X else w[0] if j in Y else w[j-core+1] for j in range(len(E))]
        def price(M):return sum(c[j] for j in M)
        T=B.copy()
        pick=None
        for M in sorted(R,key=price):
            if price(M)>price(Y):break
            if pick is None and red(B,mask(M))>1:pick=M
            if not fix(T,mask(M)):
                assert pick is not None
                for v in [1,0]:
                    L=B.copy();assert fix(L,mask(pick)|v)
                    z=branch(L)
                    if z:return z
                return
        p=0
        for j in sorted(T):
            if ((T[j]&1)+(T[j]&p).bit_count())%2:p|=1<<j
        p>>=1
        marks=[j for j in range(len(E)) if p>>j&1]
        tag=lambda M:len(M.intersection(marks))%2
        assert all(tag(M) for M in Q) and tag(Y) and not tag(X)
        assert all(price(M)>tag(M)*price(Y) for M in R)
        return E,c,marks,[price(M) for M in Q],price(Y)
    return branch(D)
def example():
    return set(range(16)),[(i,i+5) for i in range(6,11)],(((8,13),(9,10),(4,14),(12,15),(1,6),(2,7),(5,11)),((8,9),(1,10),(12,14),(13,15),(0,6),(3,7),(4,11)),((0,2),(6,7),(3,8),(9,10),(11,13),(5,14),(12,15)))
if __name__=='__main__':
    for mode in ('sum','strict','each','free'):print(mode,solve(*example(),mode))
