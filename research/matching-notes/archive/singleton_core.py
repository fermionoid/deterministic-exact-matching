"""Small instances of single-parity matchings and their tight-cut reductions."""
from itertools import combinations
from paired_minors_search import Case
from lonely_parity import rare,force
from root_zone import reduce

def edges(mask):
    while mask:
        j=(mask&-mask).bit_length()-1
        mask^=1<<j
        yield j
def pc(s):return bin(s).count('1')
def rank(F,p):
    if p==2:
        rows={}
        for f in F:
            r=reduce(f,rows)
            if r:rows[r.bit_length()]=r
        return len(rows)
    rows={}
    for f in F:
        r={i:1 for i in edges(f)}
        while r:
            a=max(r)
            if a not in rows:
                b=pow(r[a],-1,p)
                rows[a]={i:x*b%p for i,x in r.items()}
                break
            k=r[a]
            for i,v in rows[a].items():
                r[i]=(r.get(i,0)-k*v)%p
                if not r[i]:r.pop(i)
    return len(rows)
def cuts(g):
    n=g.n
    for s in range(3,n-1,2):
        for T in combinations(range(1,n),s):
            mask=sum(1<<j for j in T)
            X=sum(1<<i for i,r in enumerate(g.pins) if pc(r&mask)==1)
            yield T,X
def shrink(g,M,trace=False):
    """Requires M with an alternative, p singleton."""
    n=g.n
    live=0
    for c,x in g.pm:live|=x
    if pc(live)<len(g.E):
        a=list(edges(live))
        return shrink(Case(n,[g.E[i] for i in a]),sum(1<<i for i,e in enumerate(a) if (1<<e)&M),trace)
    for T,X in cuts(g):
        if not all(pc(x&X)==1 for c,x in g.pm):continue
        if trace:print("tight",T)
        H=M&X
        for A in (set(T),set(range(n))-set(T)):
            I=sum(1<<i for i,(u,v,c) in enumerate(g.E) if u not in A and v not in A)
            if any(x&H and x&I!=M&I for c,x in g.pm):continue
            L=list(edges(live^I))
            V={v:i for i,v in enumerate(sorted(A))}
            conv=lambda u:V.get(u,len(A))
            h=Case(len(A)+1,[(conv(u),conv(v),c) for u,v,c in (g.E[e] for e in L)])
            N=sum(1<<i for i,e in enumerate(L) if M&(1<<e))
            assert len(h.pm)>1 and rare(h,N) is not None
            return shrink(h,N,trace)
        raise RuntimeError("two independent changes")
    return g,M
def report(g,M,full=False):
    f=[x for c,x in g.pm]
    d=rank(f,10007)
    r=rank(f,2)
    print('G',g.n,len(g.E),len(f),"M",list(edges(M)),"force",force(g,M),"rank",d,r,"p",rare(g,M))
    print("edges",[(a,b) for a,b,c in g.E])
    print("pins",[(e,h) for e,h in combinations(edges(M),2) if not any(x>>e&x>>h&1 for x in f if x!=M)])
    if full:print("PM",[list(edges(x)) for x in f])
    for e in edges(M):
        F=[x for x in f if not x>>e&1]
        print("edge",e,"codim",d-rank(F,10007),r-rank(F,2),"remaining",len(f)-len(F))
    for T,X in cuts(g):
        if pc(X&M)==1 and not full:continue
        F=[x for x in f if pc(x&X)==1]
        if rank(F,10007)==d-1:print("cut",T,"edges",list(edges(X)),"counts",[pc(x&X) for x in [M]+[y for y in f if y!=M]],"binary",r-rank(F,2))
def pathcase(P):
    n=len(P)*2
    return Case(n,[(a,b,0) for a,b in P]+[(i,i+1,0) for i in range(n-1)]),(1<<len(P))-1
if __name__=="__main__":
    for P in [((9,0),(6,2),(4,8),(12,1),(10,5),(3,11),(13,7)),((0,4),(1,8),(2,11),(3,14),(5,15),(6,10),(7,12),(9,13))]:
        g,M=pathcase(P)
        h,m=shrink(g,M,True)
        report(h,m,True)
