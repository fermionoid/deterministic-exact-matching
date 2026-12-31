from krylov_frame import profile,packings,clear
from itertools import permutations
from collections import Counter,defaultdict
import highspy as hs
import numpy as np
import random,sys

def feasible(n, arcs, k, verbose=False, dual=True, both=False, obj=None, pin=None):
    edges=[(i,(i+1)%n) for i in range(n)]+list(arcs)
    d=len(edges)
    ll=[];rr=[];I=[];J=[];V=[]
    lower=[];upper=[]
    def col(lo=0,hi=1):
        lower.append(lo);upper.append(hi)
        return len(lower)-1
    def row(a,lo=0,hi=0):
        I.append(len(J));ll.append(lo);rr.append(hi)
        for j,v in a:
            J.append(j);V.append(v)
    xs=[col() for _ in arcs]
    for r in range(1+int(dual)):
        E=[(b,a) if r else (a,b) for a,b in edges]
        start=[[] for _ in range(n)]
        finish=[[] for _ in range(n)]
        for i,(a,b) in enumerate(E):
            start[a].append(i);finish[b].append(i)
        for v in range(n):
            T=[[col() for i in range(d)] for _ in range(n)]
            for a in range(n):
                for t in range(n+1):
                    out=[] if t==n else [(T[t][i],1) for i in start[a]]
                    flow=out+([] if not t else [(T[t-1][i],-1) for i in finish[a]])
                    b=int(a==v and t!=k)-int(t==n)
                    row(flow,b,b)
                    if len(out)>1:row(out,0,1)
            for i,x in enumerate(xs):
                row([(x,-1)]+[(T[t][n+i],1) for t in range(n)])
    lp=hs.Highs()
    lp.setOptionValue("output_flag",False)
    lp.setOptionValue("threads",1)
    lp.addVars(len(lower),np.asarray(lower,dtype=float),np.asarray(upper,dtype=float))
    lp.addRows(len(ll),np.asarray(ll,dtype=float),np.asarray(rr,dtype=float),len(J),np.asarray(I,dtype=np.int32),np.asarray(J,dtype=np.int32),np.asarray(V,dtype=float))
    if pin is not None:
        for i,c in pin.items():lp.changeColBounds(i,c,c)
    if obj is not None:
        for i,c in enumerate(obj):lp.changeColCost(i,c)
    lp.run()
    if verbose:print(lp.getModelStatus(),lp.getSolution().col_value[:len(xs)],flush=True)
    assert lp.getModelStatus() in (hs.HighsModelStatus.kOptimal,hs.HighsModelStatus.kInfeasible)
    if obj is not None:
        if lp.getModelStatus()!=hs.HighsModelStatus.kOptimal:return None
        return lp.getObjectiveValue(),lp.getSolution().col_value[:len(xs)]
    return lp.getModelStatus()==hs.HighsModelStatus.kOptimal

def run(upper,trials=0):
    rng=random.Random(5471)
    for n in range(5,upper+1):
        st=Counter()
        T=permutations(range(1,n)) if not trials else (rng.sample(range(1,n),n-1) for _ in range(trials))
        for s in T:
            p=(0,)+tuple(s)
            W=profile(p)
            if any(i in row for i,row in enumerate(W)):continue
            A=[(i,j) for i,row in enumerate(W) for j in row[1:]]
            H=packings(W)
            for k in sorted(set(range(n+1))-H,reverse=True):
                if k==1 or not clear(W,k):continue
                ok=feasible(n,A,k)
                st[ok,k]+=1
                if ok:
                    print('fail',p,k,H,flush=True)
                    feasible(n,A,k,True)
                    break
            if any(t for t,k in st):break
        print(n,st,flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
