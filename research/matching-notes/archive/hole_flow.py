"""First moments on a directed elimination graph for the hole procedure.
Each arc carries a fractional near matching before the move and after it.
"""
from collections import Counter,defaultdict
from functools import lru_cache
import highspy as hs
import numpy as np

def moves(n,C,st,mode=0):
    v,t,k=st
    if not 0<=v<=2*n or not 0<k<=t<=n:return
    if v%2==0:
        d=1 if t>v//2 or (mode&1 and t==v//2) else -1
    else:d=1 if mode&2 else -1
    mid=v+d
    if mid<0 or mid>2*n:return
    u=mid+d
    e=min(mid,v)
    w=1-e%2
    if 0<=u<=2*n:
        yield (u,t+2*w-1,k),e,min(mid,u)
    for i,(a,b) in enumerate(C,2*n):
        if a==mid or b==mid:yield (a+b-mid,t+w-1,k-1),e,i

def dag(n,C,start,mode=0):
    A={}
    @lru_cache(None)
    def ok(st):
        v,t,k=st
        if not 0<=k<=t<=n:return False
        if not k:
            if v!=2*t:return False
            A[st]=[]
            return True
        arcs=[arc for arc in moves(n,C,st,mode) if ok(arc[0])]
        if not arcs:return False
        A[st]=arcs
        return True
    ok(start)
    return A

class LP:
    def __init__(self):
        self.ll=[];self.rr=[];self.I=[];self.J=[];self.V=[]
        self.lower=[];self.upper=[]
    def col(self,lo=0,hi=1):
        self.lower.append(lo);self.upper.append(hi)
        return len(self.lower)-1
    def row(self,a,lo=0,hi=None):
        self.I.append(len(self.J));self.ll.append(lo);self.rr.append(lo if hi is None else hi)
        v=Counter()
        for j,x in a:v[j]+=x
        for j,x in v.items():
            if x:
                self.J.append(j);self.V.append(x)
    def solve(self,obj=None):
        lp=hs.Highs()
        lp.setOptionValue("output_flag",False)
        lp.setOptionValue("threads",1)
        lp.addVars(len(self.lower),np.asarray(self.lower,dtype=float),np.asarray(self.upper,dtype=float))
        lp.addRows(len(self.ll),np.asarray(self.ll,dtype=float),np.asarray(self.rr,dtype=float),len(self.J),np.asarray(self.I,dtype=np.int32),np.asarray(self.J,dtype=np.int32),np.asarray(self.V,dtype=float))
        if obj is not None:
            for i,c in obj.items():lp.changeColCost(i,c)
        lp.run()
        assert lp.getModelStatus() in (hs.HighsModelStatus.kOptimal,hs.HighsModelStatus.kInfeasible)
        if lp.getModelStatus()==hs.HighsModelStatus.kOptimal:return lp.getSolution().col_value

def add_system(lp,n,C,start,mode=0,source=None):
    A=dag(n,C,start,mode)
    if not A:
        lp.row([],1)
        return None,{}
    d=2*n+len(C)
    edge=[(i,i+1) for i in range(2*n)]+list(C)
    touch=[[] for _ in range(2*n+1)]
    for j,(a,b) in enumerate(edge):
        touch[a].append(j);touch[b].append(j)
    balance=defaultdict(list)
    trace={}
    def put(st,z,x,s=1,e=None,f=None):
        balance[st,d].append((z,s))
        for i in range(d):balance[st,i].append((x[i],s))
        if e is not None:
            balance[st,e].append((z,s))
            balance[st,f].append((z,-s))
    if source is None:source=[lp.col() for i in range(d)]
    put(start,lp.col(1),source)
    for st,arcs in A.items():
        v,t,k=st
        if not k:
            z=lp.col()
            balance[st,d].append((z,-1))
            for i in range(2*n):
                if i%2==int(i>=v):balance[st,i].append((z,-1))
        for child,e,f in arcs:
            z=lp.col()
            x=[lp.col() if j!=f else z for j in range(d)]
            for i,elist in enumerate(touch):
                lp.row([(x[j],1) for j in elist]+([(z,-1)] if i!=v else []))
            lp.row([(x[j],1) for j in range(2*n,d)]+[(z,-k)])
            lp.row([(x[j],1) for j in range(0,2*n,2)]+[(z,k-t)])
            put(st,z,x,-1)
            put(child,z,x,1,e,f)
            trace[st,child,e,f]=z,x
    for terms in balance.values():lp.row(terms)
    return source,trace

def feasible(n,C,start,mode=0,verbose=False):
    lp=LP()
    src,trace=add_system(lp,n,C,start,mode)
    if not trace:return start[2]==0 and start[0]==2*start[1] and 0<=start[1]<=n
    ans=lp.solve()
    if verbose and ans:
        print('src',[ans[i] for i in src])
        for pair,(z,x) in trace.items():
            if ans[z]>1e-7:print(pair,ans[z],[(i,round(ans[c],4)) for i,c in enumerate(x) if ans[c]>1e-7])
    return ans is not None
