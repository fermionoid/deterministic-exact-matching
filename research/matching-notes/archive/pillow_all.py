"""Arc orders from a slit sphere."""
from pillow_odd import *
@lru_cache(None)
def par(m):
    if not m:return [()]
    return [(2*r+1,)+tuple(1+x for x in A)+(0,)+tuple(2*r+2+x for x in B) for r in range(m) for A in par(r) for B in par(m-r-1)]
def planar(m):
    D=2*m+1
    for N in par(m):
        for u in range(1,m+1):
            x=0;B=[]
            while x!=D-u:
                x=(-u-1-x)%D
                x=(N[x]+u+1)%D
                B.append(min(x,D-x))
            if len(B)==m:yield tuple(B)
def oddsets(B):
    m=len(B);T,S=odd(m)
    w=[1<<(b-1) for b in B]
    return [sum(w[i] for i in range(m) if x>>i&1) for x in T if sum(w[i] for i in range(m) if x>>i&1) in S]
def normalize(B):
    r={b:i for i,b in enumerate(sorted(B),1)}
    return tuple(r[b] for b in B)
def run(m):
    ct=0;err=0;fails=0;wrong=0;ex=None;gaps=0;exgap=None;nr=set()
    for B in planar(m):
        if B in nr:continue
        nr.add(B)
        z=pairs(range(1,m+1),B)
        assert z or m<=1
        ct+=1
        F=oddsets(B)
        if not F:err+=1;continue
        g=F[0].bit_count()
        if {x.bit_count() for x in F}!=set(range(g,m+1,2)):gaps+=1;exgap=B
        if g>m-2:continue
        if all(all((x>>(a-1)^x>>(b-1))&1 for a,b in z) for x in F if x.bit_count()==g):
            fails+=1
            h=[oddmin(contract(B,t)) for t in z]
            if min(h)>g:
                wrong+=1
                if not ex:ex=(B,g,z,h,F)
    print(m,'all',ct,'no odd',err,'all split',fails,'fail shrink',wrong,ex,'gap',gaps,exgap,flush=True)
if __name__=="__main__":
    for m in range(1,12):run(m)
