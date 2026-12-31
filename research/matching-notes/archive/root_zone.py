"""Check the local common supporting graph of a small alternating cycle."""
from paired_minors_search import Case
from itertools import combinations
from random import Random

def zone(g,T,X,f,active=None):
    if active is None:active=range(len(g.E))
    S=X
    for e in active:
        if X>>e&1:continue
        for o in [0,1]:
            h=g.pair(f,e,o)
            if h and h[0]<=T+g.pm[0][0]:
                S |= 1<<e
                break
    return S

def reduce(x,rows):
    while x and x.bit_length() in rows:x^=rows[x.bit_length()]
    return x

def parity(x):
    return bin(x).count('1')%2

def sig(x,rows):
    s=x & -x
    for i,v in sorted(rows.items()):
        if parity(v&s):s|=1<<(i-1)
    return s

def full(g,T,X,rows=None,each=False):
    if rows is None:
        rows={}
        for c,m in g.pm:
            if c>T:break
            v=reduce(m^X,rows)
            if v:rows[v.bit_length()]=v
    good=0
    for c,m in g.pm:
        if c>T:break
        good|=m
    support=good^X
    lo=g.pm[0][0]
    for f in range(len(g.E)):
        if not X>>f&1:continue
        Z=zone(g,T,X,f,[e for e in range(len(g.E)) if support>>e&1])
        for c,y in g.pm:
            if c<=T or y&~Z or y>>f&1:continue
            v=reduce(y^X,rows)
            if v:
                yield f,Z,y,sig(v,rows),good

def search(n,N,kind=0,seed=0):
    rng=Random(199332+n+kind*100+seed)
    for iteration in range(N):
        rho=rng.uniform(.2,.65)
        if kind==0:
            E=[(i,j,rng.randrange(-5,13)) for i,j in combinations(range(n),2) if rng.random()<rho]
        else:
            E=[(i,i+1,0) for i in range(0,n,2)]
            E+=[(i,j,1 if kind==1 else rng.randrange(1,12)) for i,j in combinations(range(n),2)
                if i//2!=j//2 and rng.random()<rho]
        g=Case(n,E)
        if len(g.pm)<4:continue
        X=g.pm[0][1]
        rows={}
        ts=[]
        for c,m in g.pm:
            v=reduce(m^X,rows)
            if v:
                rows[v.bit_length()]=v
                if c>g.pm[0][0]:ts.append(c-1)
        for T in sorted(set(ts),reverse=True)[:4]:
            q=next(full(g,T,X),None)
            if q:
                print('bad',n,iteration,T,X,q,E,flush=True)
                return E,T,q
        g.rec.cache_clear()
if __name__=='__main__':
    for kind in [0,1,2]:
        for n in range(6,16,2):
            if search(n,500,kind):break
