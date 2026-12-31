"""Saturate missing edge weights subject to the two prescribed optima."""
from ultra_check_22_core import *
from itertools import combinations
from random import Random
from collections import Counter
import ast,sys

def load(p):
    s=open('ultra_check_22_'+p+'.txt').read().splitlines()
    return ast.literal_eval(s[-1])

def normalize(E):
    return [(u,v,(c<<len(E))+(1<<i),p) for i,(u,v,c,p) in enumerate(E)]

def roots(G):
    n,A,B,X,Y,Q,D=G.status()
    return tuple(sum(v>>(n-1) for v in T) for T in trees(Q,D)[1])

def additions(G):
    opt=G.opts(G.U)
    for i,j in combinations(range(G.N),2):
        d=G.opts(G.U^1<<i^1<<j)
        for p in range(2):
            possible=[(opt[t]>>G.m)-(d[t^p]>>G.m) for t in range(2) if d[t^p] is not None]
            if possible:
                yield i,j,max(possible),p
            else:
                yield i,j,-(1+2*sum(abs(c) for u,v,c,p0 in G.edges)),p

def one(E):
    N=1+max(max(u,v) for u,v,c,p in E)
    E=normalize(E)
    G=Graph(N,E)
    a,b,c=roots(G)
    cnt=Counter()
    known={(min(u,v),max(u,v),w,p) for u,v,w,p in E}
    for e in additions(G):
        if e in known:continue
        H=Graph(N,E+[e])
        assert [H.matching(x) for x in H.opts(H.U)]==[G.matching(x) for x in G.opts(G.U)]
        v=roots(H)
        cnt[v]+=1
        H.opts.cache_clear()
        if v[0]<a or v[1]<b or v[2]<c:
            print('improve',e,v)
            if v[2]==0:
                show(H);print(E+[e]);return
    print('one',a,b,c,cnt)
    G.opts.cache_clear()

if __name__=='__main__':
    from ultra_check_22_verify import example
    for p in sys.argv[1:] or ['lock','trap','overlap']:
        print(p)
        one(example(p).edges if p in ('lock','trap','overlap','noleaf') else load(p))
