"""Convert a floating point basis for an invariant count trajectory to integer form."""
from collections import Counter
from functools import reduce
from math import gcd
from time import time
from heapq import heapify,heappop,heappush
from hole_orbit import Orbit,cyclic
import highspy as hp


def primitive(row):
    g=0
    for v in row.values():
        g=gcd(g,v)
        if g==1:break
    if g>1:return {i:v//g for i,v in row.items()}
    return row


def null(rows,support,debug=False,seed=None):
    # Markowitz ordering with exact row operations, followed by reverse solve.
    A=[{i:v for i,v in row.items() if i in support and v} for row in rows]
    var={j:set() for j in support}
    for i,row in enumerate(A):
        for j in row:var[j].add(i)
    used=set()
    solved=[]
    def item(i):
        row=A[i]
        if not row:return
        j=min(row,key=lambda j:(len(var[j]),abs(row[j]),j))
        return ((len(var[j])-1)*(len(row)-1),len(row),abs(row[j]),i,j)
    h=[item(i) for i in range(len(A)) if A[i]]
    heapify(h)
    while h:
        u=heappop(h)
        *_,i,j=u
        if not A[i]:continue
        if u!=item(i):
            heappush(h,item(i))
            continue
        row=A[i];A[i]={}
        for c in row:var[c].remove(i)
        solved.append((j,row))
        used.add(j)
        if debug and len(used)%200==0:
            print('steps',len(used),'row',len(row),'bits',max(abs(x).bit_length() for x in row.values()),flush=True)
        for b in tuple(var[j]):
            other=A[b]
            g=gcd(row[j],other[j])
            a,l=row[j]//g,other[j]//g
            new={c:a*v for c,v in other.items()}
            for c,v in row.items():
                w=new.get(c,0)-l*v
                if not w:
                    del new[c]
                    var[c].remove(b)
                else:
                    new[c]=w
                    var[c].add(b)
            A[b]=primitive(new)
            if new:heappush(h,item(b))
    free=support-used
    if seed is None:
        if len(free)!=1:raise ValueError(("nullity",len(free),len(used)))
        v={free.pop():1}
    else:
        v={j:seed[j] for j in free}
    for j,row in reversed(solved):
        f=-sum(t*v[a] for a,t in row.items() if a!=j)
        d=row[j]
        g=gcd(d,f)
        if abs(d)!=g:
            scale=abs(d)//g
            v={a:t*scale for a,t in v.items()}
            f*=scale
        v[j]=f//d
    if max(v.values())<=0:v={a:-t for a,t in v.items()}
    assert min(v.values())>=0 and max(v.values())>0
    for row in rows:assert sum(v.get(j,0)*t for j,t in row.items())==0
    return v


def solve(m,blue,red,*,debug=False,seconds=7,spec=None,save=None):
    k=Orbit(*cyclic(m,blue,red),seconds=seconds)
    if spec is not None:
        for (u,t),j in k.var.items():
            if u==k.root and t not in spec:k.h.changeColBounds(j,0,0)
    out=k.test()
    print(m,blue,red,spec,out,flush=True)
    if type(out)!=dict:return
    bas=k.h.getBasis()
    U={i for i,x in enumerate(bas.col_status) if x==hp.HighsBasisStatus.kBasic}
    print("support",len(U),len(k.var),"positive",sum(x>0 for x in k.x),flush=True)
    w=null(k.rows,U,debug)
    v={(i,t):w[j] for (i,t),j in k.var.items() if w.get(j,0)}
    print("exact",len(v),max(v.values()).bit_length(),[(t,c) for (u,t),c in v.items() if u==k.root],flush=True)
    if save:
        with open(save,"w") as f:
            for (key,t),c in sorted(v.items()):print(",".join(map(str,key)) or "-",t,c,file=f)
    return v


if __name__=="__main__":
    for red in ([1,7],[1,5]):
        solve(18,[0,2],red,debug=True,save="./ray_H18_%s.txt"%red[-1])
