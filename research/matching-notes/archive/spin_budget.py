"""Homogeneous products of two parity spinors in 6 variables."""
from collections import defaultdict,Counter
from functools import lru_cache
from itertools import product,combinations_with_replacement
from cycle_span import pc,bits
@lru_cache(None)
def pf(U):
    if not U:return {():1}
    a=U&-U;M={}
    for j,i in enumerate(bits(U^a)):
        for tup,s in pf(U^a^(1<<i)).items():
            M[(a|1<<i,)+tup]=s*(-1)**j
    return M
@lru_cache(None)
def prod(U):
    if not U:return {(0,()):1}
    (v,p),*res=U
    out=Counter()
    for (b,x),t in prod(tuple(res)).items():
        for uv,s in pf(v).items():
            for j in (0,1):
                y=tuple(sorted(x+tuple(m+64*j for m in uv)))
                out[b+j,y]+=t*s*(-1)**(p*j)
    return {a:y for a,y in out.items() if y}
def gen(d,m,total,D=(1,)*6):
    if d==0:
        if not any(D):yield ()
        return
    if min(D)<0 or max(D)>d:return
    for v in range(m,64):
        if pc(v)%2:continue
        need=tuple(r-(v>>j&1) for j,r in enumerate(D))
        for rest in gen(d-1,v,total-pc(v),need):
            if rest and (v,0)>rest[0]:continue
            for p in range(2):
                if not rest or (v,p)<=rest[0]:yield ((v,p),)+rest
X=[3,12,48];Y=[6,24,33];R=[9,36,18]
L={(0,0):0,(0,1):3,(63,0):0,(63,1):3}
for i in range(3):
 for q in (0,1):
    for t in (X[i],63^X[i]):L[t,q]=3*q
    L[Y[i],q]=3*q-2
    L[63^Y[i],q]=3*(1-q)-1
    L[R[i],q]=3*(1-q)-1
def target(i):return (63^R[i],1)
def vector(tt):
    return tuple(sum((v>>i)&1 for v,p in tt) for i in range(6))
def weight(tt):return sum(L.get(t,-999) for t in tt)
class Basis:
 def __init__(self,m=1009):self.M=m;self.B={};self.L={}
 def add(self,d,t=None):
    d=d.copy();h=Counter();m=self.M
    while d:
        x=max(d);v=d[x]%m
        if not v:
            del d[x];continue
        if x not in self.B:
            if t is None:return False
            v=pow(v,-1,m);self.B[x]={i:v*z%m for i,z in d.items() if z%m}
            h[t]=-1;self.L[x]={u:-v*y%m for u,y in h.items() if y%m}
            return True
        for i,y in self.B[x].items():
            d[i]=(d.get(i,0)-v*y)%m
            if not d[i]:del d[i]
        for j,z in self.L[x].items():h[j]=(h[j]+v*z)%m
    return {u:(y+m//2)%m-m//2 for u,y in h.items() if y%m}
def test(T,w,show=False):
    T=tuple(sorted(T))
    good=[];B=Basis()
    u=[tt for tt in gen(len(T),0,0,vector(T)) if sum(p for v,p in tt)%2==sum(p for v,p in T)%2]
    for s in u:
        if weight(s)>=w:B.add(prod(s),s);good.append(s)
    V=B.add(prod(T))
    print('T',T,'needed',w,'products',len(u),'good',len(good),'rank',len(B.B),'found',V if V else None,flush=True)
    return u,V
if __name__=='__main__':
 T=tuple(target(i) for i in range(3))
 test(T,3)
 test(T+((0,0),),3)
 test(T+((63,0),),3)
 test(T+((63,1),),6)
