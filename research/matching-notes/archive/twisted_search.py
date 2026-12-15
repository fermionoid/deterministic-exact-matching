"""Exhaustive matching labels for small random lower cost prefixes."""
from paired_minors_search import Case
from twisted_ports import trial,optimal,combinations
from random import Random


def directions(g):
    rows={}
    if not g.pm:
        return
    X=g.pm[0][1]
    for w,m in g.pm:
        y=m^X
        while y.bit_length() in rows:
            y^=rows[y.bit_length()]
        if y:
            sig=y&-y
            for i,v in sorted(rows.items()):
                if bin(v&sig).count('1')%2:sig |= 1<<(i-1)
            yield w,sig
            rows[y.bit_length()]=y


def check(n,E,S,T,level=0):
    g=Case(n,E)
    X=g.pm[0][1]
    if level:
        F=0
        for c,p in g.pm:
            if c<=T:F|=p
        E1=[e for i,e in enumerate(E) if F>>i&1]
        S1=sum(((S>>i)&1)<<j for j,i in enumerate(i for i in range(len(E)) if F>>i&1))
        E,S=E1,S1
    out=trial(n,E,S,T,False)
    if out is not None:
        return
    out=trial(n,E,S,T,True)
    if out is None:
        return True


def hunt(n,N,level=0):
    rng=Random(20261200+100*level+n)
    for i in range(N):
        r=rng.uniform(0.28,0.8)
        E=[(u,v,rng.randrange(0,12)) for u,v in combinations(range(n),2) if rng.random()<r]
        g=Case(n,E)
        if len(g.pm)<5:continue
        if i%3==0:
            # Force competing low-cost odd cycles.
            E=[(a,b,c if a//3!=b//3 else c-12) for a,b,c in E]
            g=Case(n,E)
        w,S=list(directions(g))[-1]
        if w==g.pm[0][0]:continue
        if check(n,E,S,w-1,level):
            print('fail',i,n,E,S,w-1,flush=True)
            return True
        g.rec.cache_clear()


if __name__=="__main__":
    for level in [0,1]:
        for n in range(6,18,2):
            print('level,n',level,n,flush=True)
            if hunt(n,200,level):
                break
