"""Compare min-assignment reduction with every complete assignment by edge number."""
from itertools import product
from random import Random
from collections import Counter
from cycle_semigroup import certify, verify
from ultra_check_92_truth import packs

R=Random(9204292)
stats=Counter()


def check(n,edges,k):
    byrow=[[e for e,(u,v,c) in enumerate(edges) if u==i] for i in range(n)]
    pms=[]
    for sel in product(*byrow):
        if len(set(edges[e][1] for e in sel))==n:
            pms.append((sum(edges[e][2] for e in sel),sel))
    if not pms:
        stats["no solution"]+=1
        return
    mcost,M=min(pms)
    mate={edges[e][1]:i for i,e in enumerate(M)}
    # Row differences, then shortest-path potentials. Negative differences allowed.
    U=[(i,mate[v],c-edges[M[i]][2],e) for e,(i,v,c) in enumerate(edges) if M[i]!=e]
    p=[0]*n
    for _ in range(n):
        old=p[:]
        for i,j,c,e in U:
            p[j]=min(p[j],old[i]+c)
    arcs=[(i,j,c+p[i]-p[j]) for i,j,c,e in U]
    assert all(c>=0 for i,j,c in arcs)
    expected={(sum(1<<i for i in range(n) if sel[i]!=M[i]),cost-mcost)
              for cost,sel in pms if cost-mcost<=k}
    assert packs(n,arcs,k)==expected
    cert=certify(n,arcs,k)
    assert verify(arcs,cert)
    seen=set(pms)
    for h,choice in cert.witnesses.items():
        converted=list(M)
        for e in choice:
            converted[U[e][0]]=U[e][3]
        assert (mcost+h,tuple(converted)) in seen
    assert all(cost-mcost in cert.witnesses for cost,sel in pms if cost-mcost<=k and
               all(sel[i]==M[i] for i in cert.deleted))
    stats["solvable"]+=1
    stats["perfect matchings"]+=len(pms)
    stats["parallel to matched"]+=any(i==j for i,j,c in arcs)
    stats["generator sets"]+=bool(cert.tables)
    stats["witnesses"]+=len(cert.witnesses)


if __name__=="__main__":
    for g in product((None,-3,1),repeat=9):
        check(3,[(e//3,e%3,c) for e,c in enumerate(g) if c is not None],5)
    for _ in range(300):
        n=R.randrange(2,6)
        edges=[(i,i,R.randrange(-3,4)) for i in range(n)]
        for h in range(R.randrange(n,3*n+2)):
            edges.append((R.randrange(n),R.randrange(n),R.randrange(-5,5)))
        check(n,edges,4)
    for c in (1,2,3):
        check(6,[(i,i,-8+x*c) for i in range(6) for x in range(2)],5)
    print(dict(stats))

