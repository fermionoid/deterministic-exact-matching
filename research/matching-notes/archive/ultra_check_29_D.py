"""Scalar coefficient matrix first, then substitute equal-size blocks per variable.
Tests use only exact arithmetic over finite fields."""
from itertools import combinations
from random import Random

def graph(n=1,r=1,extras=()):
    # H starts with red. o has the blue edge to 0 and red to 2n.
    L=3*n+2; h=n+1; T=h+r; N=n+L+1
    b=lambda i:2*n+1+2*i
    edges=[(i,i+1,1-i%2) for i in range(2*n)]
    edges+=[(2*n+1+i,2*n+2+i,1-i%2) for i in range(2*L)]
    edges+=[(0,b(h),0),(2*n,b(h),1)]
    for u,v,c in extras:
        edges.append((u,b(h) if v==-1 else v,c))
    for k in range(N+1):
        if k==T:continue
        d=max(0,k-n) if k<T else min(k,L+1)
        edges.append((2*(k-d),b(min(d,L)),int(d>L)))
    assert len(set(edges))==len(edges)
    assert all(0<=i<j<2*N for i,j,c in edges)
    return N,T,edges


def coeff(N,E):
    v=2*N
    A={}
    for eid,(i,j,c) in enumerate(E):
        A[i,j,c]=(eid,1)
        A[j,i,c]=(eid,-1)
    C=[]
    for c in (0,1):
        for i,j in combinations(range(v),2):
            if (i,j,c) in A:continue
            row=[]
            for t in range(v):
                if (t,j,c) in A:row.append((v*t+i,)+A[t,j,c])
                if (i,t,c) in A:row.append((v*t+j,)+A[i,t,c])
            C.append(row)
    return C


def rank(C,assign,d=2,p=101):
    piv={}
    for entries in C:
        for a in range(d):
            row={d*j+t:b*assign[k][a*d+t]%p for j,k,b in entries for t in range(d)
                 if assign[k][a*d+t]%p}
            assert len(row)==sum(sum(bool(v%p) for v in assign[k][a*d:(a+1)*d]) for j,k,b in entries)
            while row:
                x=min(row)
                if x not in piv:
                    inv=pow(row[x],-1,p)
                    piv[x]={u:v*inv%p for u,v in row.items()}
                    break
                val=row[x]
                for u,v in piv[x].items():
                    w=(row.get(u,0)-val*v)%p
                    if w:row[u]=w
                    else:row.pop(u,None)
    return len(piv)


if __name__=='__main__':
    for n in [1,2,3]:
        N,T,E=graph(n)
        C=coeff(N,E)
        print('n,N,T,m,edges',n,N,T,len(C),len(E),flush=True)
        rnd=Random(2954)
        for d in [1,2]:
            Z=[tuple(rnd.randrange(101) for _ in range(d*d)) for _ in E]
            s=rank(C,Z,d)
            print('d, rank, deficit',d,s,d*len(C)-s,flush=True)
            if d>1 and s==len(C)*d:break


def check_cycles():
    I=(1,0,0,1);P=(0,1,1,0);Q=(1,0,0,-1)
    for N in range(2,19):
        E=[(2*i,2*i+1,0) for i in range(N)]+[(2*i+1,(2*i+2)%(2*N),1) for i in range(N)]
        C=coeff(N,E)
        V=[Q]+[I]*(N-1)+[P]+[I]*(N-1)
        assert rank(C,V,2,3)==2*len(C)
    print('oriented alternating cycles N=2..18, full modulo 3')
    for n in range(1,8):
        for r in range(1,n+1):
            N,T,E=graph(n,r)
            C=coeff(N,E)
            V=[P,Q]+[I]*(len(E)-2)
            assert rank(C,V,2,101)==2*len(C)
    print('28 original NO cycles, every coordinate nonzero, full modulo 101')


if __name__=='__main__':check_cycles()
