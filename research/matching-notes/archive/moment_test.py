"""Search integer negative-square witnesses against a count-equation table."""
from pathlib import Path
from functools import lru_cache
import numpy as np
from hole_orbit import cyclic


def data(m,r,filename):
    n,E,key=cyclic(m,[0,2],[1,r])
    key=lru_cache(None)(key)
    x={}
    for line in Path(__file__).with_name(filename).read_text().splitlines():
        if line.startswith("scale"):continue
        a,b,c=line.split()
        U=tuple(map(int,a.split(","))) if a!="-" else ()
        x[U,int(b)]=int(c)
    return E,key,x


def moment(E,key,x,t):
    H=[[0]*len(E) for i in E]
    for i,(a,b,c) in enumerate(E):
        F=frozenset((a,b))
        H[i][i]=x.get((key(F),t-c),0)
        for j,(p,q,w) in enumerate(E[:i]):
            U=F|{p,q}
            if len(U)==4:
                H[i][j]=H[j][i]=x.get((key(U),t-c-w),0)
    return H


def check(m,r,name,parity):
    E,key,x=data(m,r,name)
    for t in range(parity,m+1,2):
        v=x.get(((),t),0)
        if not v:continue
        H=moment(E,key,x,t)
        M=np.array(H,dtype=float)/float(v)
        e,V=np.linalg.eigh(M)
        if e[0]>-1e-8:
            print(m,t,"screened")
            continue
        for scale in range(1,201):
            L=[round(float(z)*scale) for z in V[:,0]]
            q=sum(c*L[i]*L[j] for i,row in enumerate(H) for j,c in enumerate(row))
            if q<0:
                print(m,t,"violates",round(e[0],6),scale,q,flush=True)
                print(" ".join(map(str,L)),flush=True)
                break


if __name__=='__main__':
    check(16,5,"hole_count_missing.txt",0)
    check(18,7,"hole_count_extra.txt",1)
