"""Incidence graphs of upper gaps."""
from gap_forest import *
from tour_winding import perms
def top_graph(l,h,n):
    adj={S:set() for S in l}
    for T,(a,b) in h.items():
        x=tuple(i for i in T if i+1!=a) if a else None
        y=tuple(i for i in T if i+1!=b) if b!=n+1 else None
        if x is not None:adj[x].add(y)
        if y is not None:adj[y].add(x)
    seen=set()
    for s in adj:
        if s in seen:continue
        q=[s]
        seen.add(s)
        tree=0
        leaves=0
        for t in q:
            for y in adj[t]:
                if y is None:leaves+=1
                else:
                    tree+=1
                    if y not in seen:seen.add(y);q.append(y)
        yield q,tree//2-len(q)+1,leaves
def tab(p):
    n=len(p)
    o=next(iter(set(range(n+1))-set(p)))
    ls=layers(p)
    for k in range(n):
        l,h=ls[k:k+2]
        s=sum(a<=o<b for a,b in l.values())
        ex=Counter()
        for c,b,t in top_graph(l,h,n):
            ex[bool(b),bool(t),bool(any(l[S][0]<=o<l[S][1] for S in c))]+=1
        yield k,len(l),len(h),s,ex
if __name__=='__main__':
    for n in [4,6,8]:
        Q=Counter()
        for j,p in enumerate(perms(n+1)):
            for k,a,b,s,e in tab(p[:-1]):Q.update(e)
            if j==1200:break
        print(n,Q)
        print(list(tab(p[:-1])))
