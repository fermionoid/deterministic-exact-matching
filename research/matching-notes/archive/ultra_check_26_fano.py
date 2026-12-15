"""All signs on the seven prescribed triangular supports of the Fano plane."""
from itertools import product
from collections import Counter


def bits(mask):
    while mask:
        t=mask&-mask
        yield t.bit_length()-1
        mask-=t


def pm(adj,rem,moved=0,edges=0):
    if not rem:
        yield moved,edges
        return
    i=(rem&-rem).bit_length()-1
    for j,e in adj[i]:
        if rem>>j&1:
            yield from pm(adj,rem^(1<<i)^(1<<j),moved|((1<<(i//2)) if e else 0),edges|e)


def graph(lines,state):
    counter=[0]*7
    edges=[]
    for row in lines:
        d=[]
        for x in row:
            b=counter[x]
            counter[x]+=1
            d.append(2*x+((state[x]<<1)>>b&1))
        edges.extend((d[i]^1,d[(i+1)%3]) for i in range(3))
    adj=[[(i^1,0)] for i in range(14)]
    for j,(u,v) in enumerate(edges):
        adj[u].append((v,1<<j))
        adj[v].append((u,1<<j))
    return adj,edges


def rank_test(bad):
    piv={}
    for x in bad:
        row=2*x+1
        while row>1:
            i=row.bit_length()
            if i not in piv:
                piv[i]=row
                break
            row^=piv[i]
        if row==1:return False
    return True


def run():
    lines=[(i,(i+1)%7,(i+3)%7) for i in range(7)]
    supports=[sum(1<<x for x in row) for row in lines]
    assert all(any(not (a&l) for l in supports)==(not any(l&a==l for l in supports)) for a in range(128))
    F=supports[0]  # minimal blockers are lines, equivalent by a cyclic shift
    hist=Counter()
    for state in product(range(4),repeat=7):
        adj,edges=graph(lines,state)
        # A nonmatching edge changes the pair containing either endpoint.
        # Infer supports from all edges, including pairs met only at second endpoint.
        cover=[(1<<(a//2))|(1<<(b//2)) for a,b in edges]
        bad=[]
        for _,x in pm(adj,(1<<14)-1):
            mask=0
            for z in bits(x):mask|=cover[z]
            if mask&F:bad.append((mask,x))
        S={a for a,b in bad}
        assert S.issuperset(supports)
        meet=all(a&b for a in S for b in S)
        consistent=rank_test(b for a,b in bad)
        hist[meet,consistent]+=1
        if meet and hist[meet,consistent]==1:print('meet example',state,edges)
    print('pairwise intersecting, parity-consistent',dict(hist))


if __name__=='__main__':run()
