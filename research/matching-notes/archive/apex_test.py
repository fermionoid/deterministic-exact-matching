"""Experiments with a universal apex all of whose spokes are optimal."""
from paired_minors_search import Case
from root_zone import reduce,sig
from itertools import combinations
from random import Random

def normalize(h,E,lex=False):
    if lex:E=[(i,j,(w<<len(E))+(1<<e)) for e,(i,j,w) in enumerate(E)]
    a=Case(h,E)
    mins=[a.rec(a.full^(1<<i)) for i in range(h)]
    if not all(mins):return
    costs=[l[0][0] for l in mins]
    return E+[(i,h,-costs[i]) for i in range(h)]

def failures(g,p=2,ties=False):
    X=g.pm[0][1]
    rows={}
    prices={}
    for w,m in g.pm:
        a=[i for i in range(len(g.E)) if m>>i&1]
        selected=w==0
        for pins in combinations(a,p):
            if pins not in prices:
                prices[pins]=w
                selected=True
            elif ties and prices[pins]==w:selected=True
        if selected:
            y=reduce(m^X,rows)
            if y:rows[y.bit_length()]=y
        v=reduce(m^X,rows)
        if v:
            yield w,m,sig(v,rows)
            rows[v.bit_length()]=v

def stress(h,N,p=2,seed=0,lex=False):
    rng=Random(1792+h+seed)
    done=0
    for i in range(N):
        r=rng.uniform(.18,.52)
        E=[(x,y,rng.randrange(0,15)) for x,y in combinations(range(h),2) if rng.random()<r or (y-x)%h in (1,h-1)]
        F=normalize(h,E,lex)
        if F is None:continue
        g=Case(h+1,F)
        done+=1
        hit=next(failures(g,p),None)
        if hit:
            print("fail",p,h,i,hit,next(failures(g,p,True),None),F,flush=True)
            return hit
        g.rec.cache_clear()
    print(h,done,"passed",p,flush=True)

if __name__=="__main__":
    for p in [1,2]:
        for h in range(5,16,2):
            if stress(h,500 if h<13 else 120,p):break
