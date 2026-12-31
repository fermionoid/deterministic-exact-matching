"""Enumerate rows and perform binary elimination over the active graph."""
from ultra_check_51_routes import *
def rows(E,q):
    allm=(1<<(q*2))-1
    I=[[] for _ in range(q*2)]
    for e,(a,b) in enumerate(E):
        I[a].append((b,e));I[b].append((a,e))
    def rec(V):
        if not V:
            yield 0
            return
        a=(V&-V).bit_length()-1
        for b,e in I[a]:
            if V>>b&1:
                for M in rec(V^(1<<a)^(1<<b)):yield M|1<<e
    return rec(allm)
def bits(m):
    while m:
        x=m&-m;yield x.bit_length()-1;m-=x
def add(B,x):
    while x>=2:
        i=x.bit_length()-1
        if i not in B:B[i]=x;return True
        x^=B[i]
    return not x
