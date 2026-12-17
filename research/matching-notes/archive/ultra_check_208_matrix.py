"""Exact integer tests of the first two sections of tour_switch.md."""
from itertools import permutations
from math import factorial,prod

def det(mat):
    # Bareiss, with arbitrary pivoting by row.
    if not mat:return 1
    M=[row[:] for row in mat]
    scale=sgn=1
    n=len(M)
    for a in range(n-1):
        if not M[a][a]:
            i=next((i for i in range(a+1,n) if M[i][a]),None)
            if i is None:return 0
            M[a],M[i]=M[i],M[a]
            sgn=-sgn
        piv=M[a][a]
        for i in range(a+1,n):
            for j in range(a+1,n):
                z=piv*M[i][j]-M[i][a]*M[a][j]
                assert z%scale==0
                M[i][j]=z//scale
        scale=piv
    return sgn*M[-1][-1]

def distances(p):
    m=len(p)
    table=[[None]*m for _ in p]
    for start in range(m):
        i=start
        for k in range(m):
            if table[i][start] is not None:return None
            table[i][start]=k
            i=p[i]
    return table

def restrict(M,J):
    return [[M[i][j] for j in J] for i in J]

def signature(p,S):
    nxt=list(range(1,2*len(p)))+[0]
    val=[0]*len(nxt)
    for i in S:
        a,b=2*i,2*p[i]+1
        val[a],val[b]=1,-1
        nxt[a],nxt[b]=nxt[b],nxt[a]
    s=[]
    for i in range(len(nxt)):
        if nxt[i] is None:continue
        t=0
        while nxt[i] is not None:
            t+=val[i]
            nxt[i],i=None,nxt[i]
        s.append(t)
    signs=[a for a in val if a]
    ok=all(a!=b for a,b in zip(signs,signs[1:]+signs[:1]))
    return s,ok

def test(m):
    base=1<<(4*m+factorial(m).bit_length()+4)
    q=[base**i for i in range(m+1)]
    lcount=stests=chains=0
    for p in permutations(range(m)):
        V=[p.index(i) for i in range(m)]
        U=[(i+1)%m for i in p]
        du,dv=distances(U),distances(V)
        if du is None or dv is None:continue
        lcount+=1
        num=[[q[du[i][j]]-q[m-dv[i][j]] if i!=j else 0 for j in range(m)] for i in range(m)]
        at1=[[m-du[i][j]-dv[i][j] if i!=j else 0 for j in range(m)] for i in range(m)]
        lead=[[int(U[j]==i)-int(p[j]==i) for j in range(m)] for i in range(m)]
        good=set()
        for ss in range(1,1<<m):
            stests+=1
            S=[i for i in range(m) if ss>>i&1]
            J=[i for i in range(m) if not (ss>>i&1)]
            s,ok=signature(p,S)
            assert sum(s)==0 and sum(abs(t) for t in s)<=2*len(S)
            # q[m] * P: clear negative exponents individually.
            yP=q[m+sum(t for t in s if t<0)] *prod(1-q[t] if t>=0 else q[-t]-1 for t in s)
            assert yP*(1-q[m])**len(J)==-(1-q[m])**2*det(restrict(num,J))
            top=0 if not ok else (-1)**sum(t>0 for t in s)
            assert top==(-1)**len(S)*det(restrict(lead,J))
            value=det(restrict(at1,J))
            assert m*m*value==(s[0]**2 if len(s)==2 else 0)*m**len(J)
            if value:good.add(ss)
        # Every nonempty remaining principal block, every choice of its first row.
        for ss in good:
            for i in range(m):
                if ss>>i&1:continue
                assert any((ss|(1<<i)|(1<<j)) in good and at1[i][j] for j in range(m) if not (ss>>j&1))
        for i in range(m):
            assert 1<<i in good
            chains+=1
    print('m P1F subsets starts',m,lcount,stests,chains)

if __name__=='__main__':
    for m in (3,5,7):test(m)
