"""Interlacing rows, gaps, and matroid propagation."""
from itertools import permutations
from random import Random
from collections import defaultdict,Counter

def gap(S,p):
    """rows 1..n, p[i-1] in 0..n. Returns half-open empty column gap."""
    u=[0]+[a+1 for a in S]+[len(p)+1]
    v=sorted(p[a] for a in S)
    i=0
    empty=None
    for a,b in zip(u,u[1:]):
        if i<len(v) and a<=v[i]<b:i+=1
        elif empty:return None
        else:empty=a,b
    return empty if i==len(v) else None

def record(S,p):
    return len(S),sum(p[i]-i for i in S)

def layers(p):
    q={(): (0,len(p)+1)}
    r=[]
    while q:
        r.append(q)
        Q={}
        for S,(a,b) in q.items():
            for i,c in enumerate(p):
                if a<=c<b:
                    T=tuple(sorted(S+(i,)))
                    assert i not in S
                    z=gap(T,p)
                    assert z and i+1 in z
                    Q[T]=z
        q=Q
    return r

def forest(group,n):
    t=list(range(n+2))
    def rep(a):
        while t[a]!=a:a=t[a]
        return a
    F=set()
    for s,(i,j) in group:
        a=rep(i)
        b=rep(j)
        if a!=b:
            F.add(s)
            t[a]=b
    return F

def propagate(p,w=None,rule=0):
    n=len(p)
    if w==None:w=[1<<i for i in range(n)]
    score=lambda S:sum(w[i] for i in S)
    prev=set()
    for k,allS in enumerate(layers(p)):
        groups=defaultdict(list)
        for S,I in sorted(allS.items(),key=lambda t:score(t[0])):
            groups[record(S,p)].append((S,I))
        current=set()
        for key,g in groups.items():
            def valid(S,I):
                return not S or any(tuple(i for i in S if i+1!=j) in prev for j in I if j in range(1,n+1))
            q=list(filter(lambda t:valid(*t),g))
            if rule in [0,1]:
                F,F0=forest(g,n),forest(q,n)
                if (F!=F0 if not rule else len(F0)!=len(F)):return key,F-F0,prev,allS
                current.update(F0)
            elif rule==2:
                h,h0=dict(),dict()
                for S,I in reversed(g):h[I]=S
                for S,I in reversed(q):h0[I]=S
                if h.keys()!=h0.keys():return key,set(h.values())-set(h0.values()),prev,allS
                current.update(h0.values())
            elif rule==3:
                h0={}
                for S,(a,b) in reversed(q):
                    for i in range(a,b):h0[i]=S
                for S,(a,b) in g:
                    if any(i not in h0 for i in range(a,b)):return key,{S},prev,allS
                current.update(h0.values())
        prev=current

if __name__=='__main__':
    from tour_winding import perms
    for mode in ('perms','all'):
        checks=set(range(4))
        for n in range(2,15):
            if not checks:break
            src=permutations(range(n+1),n) if mode=='all' else (tuple(p[i] for i in range(n)) for p in perms(n+1)) if n%2==0 else []
            for j,p in enumerate(src):
                for r in list(checks):
                    q=propagate(p,rule=r)
                    if q is not None:
                        print(mode,n,r,p,q[:2],flush=True)
                        checks.remove(r)
                if not checks or j==5000:break
