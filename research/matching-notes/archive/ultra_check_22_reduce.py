from ultra_check_22_extract import *
import numpy as np


def constraints(E):
    n=7
    G=Graph(n*2,E)
    verts=(1<<(n*2))-1
    def enum(U):
        if not U:
            yield 0
            return
        u=(U&-U).bit_length()-1
        for v,e in G.adj[u]:
            if U>>v&1:
                for F in enum(U^G.mask[e]):yield F|1<<e
    def row(F):
        return np.array([(F>>i)&1 for i in range(n,len(E))],dtype=float)
    A=[]
    for S in [verts]+[verts^1<<(2*i)^1<<(2*j+1) for i in range(n) for j in range(n)]:
        sets=list(enum(S))
        d=min(sets,key=G.cost)
        for p in range(2):
            M=[F for F in sets if G.parity(F)==p]
            if not M:continue
            P=min(M,key=G.cost)
            A.extend(row(F)-row(P) for F in M if F!=P)
            if P!=d:A.append(row(P)-row(d))
    G.opts.cache_clear()
    return np.unique(np.array(A),axis=0)


def simplex(A):
    n,m=A.shape
    D=np.zeros((2*m+1,n+1))
    D[:m,:n]=A.T
    D[m:-1,:n]=-A.T
    D[:-1,n]=1.
    D[-1,:n]=-1.
    basic=list(range(n,n+2*m))
    rest=list(range(n))
    for it in range(3000):
        j=int(np.argmin(D[-1,:n]))
        if D[-1,j]>-1e-7:
            v=np.zeros(2*m)
            for k,x in enumerate(rest):
                if x>=n:v[x-n]=D[-1,k]
            v=v[:m]-v[m:]
            assert np.min(A@v)>.999
            return v
        q=np.where(D[:-1,j]>1e-7)[0]
        assert len(q)
        i=q[np.argmin(D[q,n]/D[q,j])]
        t=D[i,j];D[i,j]=1.
        D[i]/=t
        col=D[:,j].copy();col[i]=0.;D[:,j]=0.;D[i,j]=1/t
        D-=col[:,None]*D[i]
        basic[i],rest[j]=rest[j],basic[i]
    raise RuntimeError('pivot cap')


def reduce(E,ok):
    for k in range(len(E)-1,13,-1):
        H=E[:k]+E[k+1:]
        if ok(info(H)):E=H
    A=constraints(E);x=simplex(A)
    for d in range(1,200):
        c=np.round(d*x).astype(int)
        if np.min(A@c)>0:break
    E=E[:7]+[(u,v,int(w),p) for (u,v,_,p),w in zip(E[7:],c)]
    assert ok(info(E))
    return E


if __name__=='__main__':
    L=list(scan('t7'))
    for tag,test in [('overlap',lambda s:len(s[1][2])-len(s[1][1])>=2 and not s[-1]),('trap',lambda s:s[4] and not s[-1] and len(s[1][1])<=4)]:
        E=min((E for E,s in L if test(s)),key=len)
        E=reduce(E,test)
        print(tag,E)
        print(info(E))
        show(Graph(14,E))
