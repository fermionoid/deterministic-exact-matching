"""Search for positive linear dependences of signed geometric assignment polynomials."""
from itertools import permutations
from math import comb
import numpy as np
import highspy as hs


def sign(p):
    return (-1)**sum(v>w for i,v in enumerate(p) for w in p[i+1:])


def terms(p):
    out={(0,0):sign(p)}
    for i,w in enumerate(p):
        new={}
        for (l,q),a in out.items():
            for j in range(w+1):
                u=(l+j,q+i*j)
                new[u]=new.get(u,0)+a*comb(w,j)
        out=new
    return out


def find(n,sym=True,cap=1.,save=False,max_time=40,binary=False):
    L=[p for p in permutations(range(n)) if not sym or p<p[::-1]]
    rindex={}
    starts=[]
    coeffs=[]
    rows=[]
    deg=n*(n-1)//2
    for p in L:
        starts.append(len(rows))
        t=terms(p)
        if sym:
            for (l,q),v in list(t.copy().items()):
                key=(l,l*(n-1)-q)
                t[key]=t.get(key,0)+v*sign(tuple(range(n))[::-1])
        for key,v in t.items():
            if v and (not sym or 2*key[1]<=key[0]*(n-1)):
                rows.append(rindex.setdefault(key,len(rindex)))
                coeffs.append(v)
    N,R=len(L),len(rindex)
    print("model",n,N,R,len(rows),flush=True)
    m=hs.Highs()
    m.setOptionValue('output_flag',False)
    m.setOptionValue('time_limit',float(max_time))
    m.setOptionValue('threads',1)
    m.setOptionValue('primal_feasibility_tolerance',1e-8)
    m.addRows(R,np.zeros(R),np.zeros(R),0,[],[],[])
    m.addCols(N,-np.ones(N),np.zeros(N),np.ones(N)*cap,len(rows),np.asarray(starts,np.int32),
              np.asarray(rows,np.int32),np.asarray(coeffs,np.float64))
    if binary:
        m.changeColsIntegrality(N,np.arange(N,dtype=np.int32),np.ones(N,dtype=np.uint8))
        m.changeColsCost(N,np.arange(N,dtype=np.int32),np.ones(N))
        m.addRows(1,np.ones(1),np.asarray([N],float),N,[0],np.arange(N,dtype=np.int32),np.ones(N))
    m.run()
    x=m.getSolution().col_value
    active=[(p,a) for p,a in zip(L,x) if a>1e-6]
    print(m.getModelStatus(),m.getObjectiveValue(),len(active),flush=True)
    if save and active:
        with open('geomsign_'+str(n)+'.txt','w') as out:
            for p,a in active: print(''.join(map(str,p)),a,file=out)
    return active


if __name__=="__main__":
    for n in range(3,8):
        find(n)
