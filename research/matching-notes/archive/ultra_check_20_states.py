"""Exhaust all small block-deletion patterns by two-port transfer matrices."""
from collections import Counter
from math import comb
from functools import lru_cache
from itertools import combinations,product
from ultra_check_20_family import Builder,gadget
from ultra_check_20_local import replace,true_table

if not __debug__:
    raise RuntimeError('Run with assertions')
X=1<<512


def matrix_product(A,B):
    a,b,c,d=A
    e,f,g,h=B
    return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h


def internal(N):
    G=Builder(4,3)
    old=len(G.side)
    G.edges={}
    arcs=gadget(N) if N else None
    x,y=G.B(arcs,1)
    u,v=G.B(arcs,0)
    w,p=G.vertex(1),G.vertex(0)
    for a,b in [(y,w),(u,w),(p,v)]:
        G.link(a,b)
    n=len(G.side)-old
    adj=[[] for _ in range(n)]
    for (a,b),c in G.edges.items():
        a-=old
        b-=old
        adj[a].append((1<<b,X**c))
        adj[b].append((1<<a,X**c))
    full=(1<<n)-1
    @lru_cache(None)
    def count(rem):
        if not rem:
            return 1
        i=rem&-rem
        return sum(factor*count(rem^i^bit) for bit,factor in adj[i.bit_length()-1] if rem&bit)
    def signature(I):
        out=[]
        for l,r in product(range(2),repeat=2):
            used=(l<<(x-old))|(r<<(p-old))
            out.append(0 if used&I else count(full^(I|used)))
        return tuple(out)
    M=signature(0)
    scale=N or (X+1)
    assert M==(scale,0,0,scale)
    # Deletion of the two ends of the first B leaves one 00 configuration.
    assert signature((1<<(x-old))|(1<<(y-old)))==(1,0,0,0)
    groups=[]
    for d in range(5):
        groups.append(Counter(signature(sum(1<<v for v in I)) for I in combinations(range(n),d)))
    count.cache_clear()
    return n,groups


def all_chains(N,b):
    n,groups=internal(N)
    states=[Counter() for _ in range(5)]
    states[0][(1,0,0,1)]=1
    if not N:
        # The complete 10-point block has degree <=3 including links.
        assert 4**(n*b+1)<X
    for i in range(b):
        T=[Counter() for _ in range(5)]
        for d in range(5):
            for a in range(d+1):
                for A,h in states[d-a].items():
                    for B,q in groups[a].items():
                        T[d][matrix_product(A,B)]+=h*q
        states=T
        for d in range(5):
            assert sum(states[d].values())==comb(n*(i+1),d)
    for d in range(5):
        for M in states[d]:
            for v in M:
                if not v:
                    continue
                if N:
                    assert v%N==0
                else:
                    co=[]
                    while v:
                        v,t=divmod(v,X)
                        co.append(t)
                    while co and co[0]==0:
                        co.pop(0)
                    assert len(co)>=b-d+1 and all(co[:b-d+1]) and all(co[-(b-d+1):])
    print('N,blocks,vertices',N,b,n*b,'patterns',sum(sum(T.values()) for T in states),
          'distinct signatures by deletions',list(map(len,states)),flush=True)


def parallel_scope():
    E=[(a,b,0) for a in [0,1] for b in [2,3]]
    # y=0, x=2, internal left=1 and right=3.
    H=[(0,3,0),(0,3,0),(1,2,0),(1,3,0),(1,3,0)]
    replace(4,E,true_table(4,E),0,2,H,0,0,exact=True)
    print('parallel scope example passed',flush=True)


if __name__=='__main__':
    parallel_scope()
    for N in (2,3,5,7):
        all_chains(N,5)
    for b in (12,14):
        all_chains(0,b)
