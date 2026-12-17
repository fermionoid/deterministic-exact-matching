"""Round 93. Black-box checks of compression, q, and externally bound verification."""
from copy import deepcopy
from random import Random
from dataclasses import replace
from cycle_semigroup import certify,verify,Certificate
from collections import Counter

rng=Random(93911)
stats=Counter()
n=2**4096+117

def compact_case(m,k,arcs):
    # A huge ambient vertex set, preserving the relative order of dense ids.
    old=sorted({v for a in arcs for v in a[:2]})
    dense={v:i for i,v in enumerate(old)}
    ids=[(n//(len(old)+1))*(j+1)-rng.randrange(40) for j in range(len(old))]
    sparse=[(ids[dense[v]],ids[dense[u]],w) for v,u,w in arcs]
    orig=[(dense[v],dense[u],w) for v,u,w in arcs]
    a=certify(n,sparse,k)
    b=certify(len(ids),orig,k)
    assert a.n==n and a.cutoff==k
    assert a.deleted=={ids[i] for i in b.deleted}
    assert (a.scale,a.tables,a.witnesses)==(b.scale,b.tables,b.witnesses)
    assert verify(sparse,a,n=n,k=k)
    assert verify(sparse,a)
    assert not verify(sparse,a,n=n+1,k=k)
    assert not verify(sparse,a,n=n,k=k+1)
    assert not verify(sparse,replace(a,n=n+1),n=n,k=k)
    assert not verify(sparse,replace(a,cutoff=k+1),n=n,k=k)
    assert not verify(sparse,replace(a,deleted=a.deleted|{0}),n=n,k=k)
    q=(len(ids)+1).bit_length()
    for d,table in a.tables.items():
        assert len(table)==4*a.scale*q
        uses=Counter(sparse[e][0] for cycle in table for e in cycle)
        assert max(uses.values())<3*q
    stats["dense vs sparse"]+=1
    stats["tables"]+=len(a.tables)
    stats["with deleted"]+=bool(a.deleted)
    stats["second trial"]+=a.scale>1


if __name__=="__main__":
    for m in (0,1,2,3,4,5,6,7,8,13,14,15,16,17,30,31,32):
        assert 2**((m+1).bit_length()-1)<m+2<=2**((m+1).bit_length())
        arcs=[(i,i,1) for i in range(m)]
        compact_case(m,2,arcs)
        compact_case(m,0,arcs)
    compact_case(4,5,[(i,i,1) for i in range(4)])
    for _ in range(200):
        m=rng.randrange(2,11)
        arcs=[(rng.randrange(m),rng.randrange(m),rng.choice([0,1,2,3,2**1024]))
              for _ in range(rng.randrange(30))]
        compact_case(m,rng.randrange(1,5),arcs)
    assert not verify([(1,1,1)],Certificate(1,1,1,{},set(),{0:()}))
    assert not verify([],Certificate(1,1,1,{0:[],2:[]},set(),{0:()}))
    arcs=[(i,i,1) for i in range(4)]
    cert=certify(4,arcs,1)
    assert len(cert.tables[1])==12
    for bad in [replace(cert,scale=b) for b in (0,-2,3,True)]+[
            replace(cert,tables={0:[]}),replace(cert,tables={2:[]}),
            replace(cert,tables={1:cert.tables[1][1:]}),
            replace(cert,tables={1:[(0,)]*12}),
            replace(cert,tables={1:[(-1,)]*12}),
            replace(cert,deleted={5}),replace(cert,witnesses={0:(),1:(4,)}),
            replace(cert,witnesses={0:(),1:(False,)}),
            replace(cert,witnesses={0:()})]:
        assert not verify(arcs,bad,n=4,k=1)
        stats["invalid certs rejected"]+=1
    assert verify(arcs,replace(cert,tables={1:[(0,)]*10+[(1,)]*2}),n=4,k=1)
    z=Certificate(4,0,1,{},set(),{0:()})
    assert verify(arcs,z) and not verify(arcs,z,n=4,k=1)
    assert verify(arcs,Certificate(4,1,1,{},set(range(4)),{0:()}),n=4,k=1)
    print(dict(stats))

