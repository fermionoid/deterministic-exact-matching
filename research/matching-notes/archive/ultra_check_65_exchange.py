"""Stress the local exchange lemma with small exactly scaled graphs.
The early large-point deletion and center selection are NOT applied here.
"""
from collections import Counter, defaultdict
from random import Random

U = 10**8
q = U//10**5
r = q//8
stats=Counter()


def paths(graph, start):
    def visit(P):
        yield P
        for v in graph[P[-1]]:
            if v not in P:
                yield from visit(P+(v,))
    return list(visit((start,)))


def cat(*args):
    acc = args[0]
    for path in args[1:]:
        assert acc[-1]==path[0]
        acc += path[1:]
    return acc


def partitions(A,H,fee):
    # Split at *every* choice of shared interior point, in all orders.
    common=set(A[1:-1]) & set(H[1:-1])
    assert A[0]==H[-1] and A[-1]==H[0] and fee(A)+fee(H)<0
    if not common:
        assert len(set(cat(A,H)))==len(A)+len(H)-2
        yield A,H
        return
    stats['split']+=1
    for x in sorted(common):
        i=A.index(x)
        j=H.index(x)
        for W,Z in [(A[:i+1],H[j:]),(A[i:],H[:j+1])]:
            if fee(W)+fee(Z)<0:
                yield from partitions(W,Z,fee)


def erase(H,fee):
    # Evaluate all pairwise cycle erasures. Retained indices identify
    # original arcs even when several occurrences have the same endpoints.
    def rec(indices):
        path=(H[0],)+tuple(H[i+1] for i in indices)
        repeats=[(i,j) for i in range(len(path)) for j in range(i+1,len(path))
                 if path[i]==path[j]]
        if not repeats:
            yield path,indices
            return
        stats['erase']+=1
        for i,j in repeats:
            assert fee(path[i:j+1])>=0
            yield from rec(indices[:i]+indices[j:])
    return rec(tuple(range(len(H)-1)))


def test(p, w, o, b):
    def mass(P):
        return sum(p[i] for i in P[:-1])
    def fee(P):
        return sum(w[e] for e in zip(P,P[1:]))
    def mu(P):
        return fee(P)+2*mass(P)
    assert all(z+p[u]>=0 for (u,v),z in w.items())
    V=range(len(p))
    graph=[[y for y in V if (i,y) in w] for i in V]
    allp=[paths(graph,i) for i in V]
    cycles=[]
    for v in V:
        for P in allp[v]:
            if min(P)!=v or (P[-1],v) not in w:
                continue
            C=P+(v,)
            if -U<fee(C)<0:
                return
            if fee(C)<0:
                cycles.append(C)
    if not cycles:
        return
    m=min(mass(C) for C in cycles)
    S={}
    for A in allp[o]:
        if mu(A)<=128*q:
            S.setdefault(A[-1],[]).append(A)
    prefixes={v:[] for v in V}
    for s in S:
        for P in allp[s]:
            if mass(P)<r:
                prefixes[P[-1]].append(P)
    suffix={}
    for C in cycles:
        if mass(C)>m+r or b not in C or b not in S:
            continue
        j=C.index(b)
        rotated=C[j:]+C[1:j+1]
        for k in range(1,len(rotated)-1):
            R,G=rotated[:k+1],rotated[k:]
            if not(mass(G)>=q and mu(G)<=64*q):
                continue
            t=R[-1]
            if any(mu(R[i:])>U//8 and mass(R[i:])<=130*q for i in range(len(R))):
                continue
            for T in allp[t]:
                if T[-1]!=o or mass(T)>q//8 or mu(T)>64*q:
                    continue
                stats['witnesses']+=1
                for i in range(len(R)):
                    suffix.setdefault(R[i:],T)
    if not suffix:
        return
    stats['instances']+=1
    def value(Q):
        return min([r]+[mass(P) for i,v in enumerate(Q) for P in prefixes[v]
                        if fee(P)+fee(Q[i:])<-U//2])
    d={Q:value(Q) for Q in suffix}
    jump={}
    for Q in suffix:
        v=Q[0]
        if len(Q)==1:
            assert d[Q]==r
            continue
        if v==b:
            assert d[Q]==0
        gap=d[Q[1:]]-d[Q]
        assert 0<=gap<=p[v]
        if gap:
            jump[Q]=d[Q]
            stats['rises']+=1
    for Q1 in jump:
        for Q in jump:
            if Q1[0]==Q[0] and abs(fee(Q1)-fee(Q))<=U//4:
                assert jump[Q1]==jump[Q]
                stats['equal']+=Q1!=Q
    # Stronger than the main argument: try *all* admissible short prefixes
    # at a shared first point, not just minimizers at strict rises.
    for Q1 in suffix:
        v=Q1[0]
        for P in prefixes[v]:
            if fee(P)+fee(Q1)>=-U//2:
                continue
            for Q,T in suffix.items():
                if Q[0]!=v or Q==Q1 or abs(fee(Q1)-fee(Q))>U//4:
                    continue
                stats['transfer']+=1
                if fee(P)+fee(Q)>=-U//2:
                    stats['direct_failed']+=1
                assert d[Q]<=mass(P)
                H=cat(P,Q,T)
                assert mass(H)<m
                for A in S[P[0]]:
                    assert fee(A)+fee(H)<0
                    if fee(A)+fee(H)>-U:
                        stats['negative_walk_gap']+=1
                    for H0,idx in erase(H,fee):
                        assert fee(A)+fee(H0)<0
                        outputs=list(partitions(A,H0,fee))
                        assert outputs
                        for ac,hc in outputs:
                            zfee=fee(ac)+fee(hc)
                            assert zfee<=-U
                            off=H0.index(hc[0])
                            use=idx[off:off+len(hc)-1]
                            start=len(P)-1
                            end=start+len(Q)-1
                            kept=[i-start for i in use if start<=i<end]
                            assert kept and kept==list(range(kept[0],kept[-1]+1))
                            y,z=kept[0],kept[-1]+1
                            pre=hc[:hc.index(Q[y])+1]
                            assert pre[0] in S and mass(pre)<=mass(P)
                            assert mass(Q[z:])<=130*q and mu(Q[z:])<=U//8
                            assert fee(pre)+fee(Q[y:])<-U//2
                            stats['trim_start']+=y>0
                            stats['trim_end']+=z<len(Q)-1
                            stats['certificates']+=1


def main():
    rng=Random(6504)
    for i in range(100):
        p=[q,12,14,15,2*U,10,9,8,q]
        w={(0,1):0,(1,2):150*q,(2,3):0,(1,3):160*q,(3,4):0,
           (3,2):6*U//10,(4,5):-104*U//100,(4,6):-120*U//100,
           (5,0):0,(6,0):0,(5,6):0,(6,5):0,(0,5):0,(5,8):0,(8,1):0}
        if i:
            for a in [1,2,3,5,6,7]:
                p[a]=rng.randrange(1,40)
            for e in [(0,5),(5,8),(8,1),(6,5),(5,6),(1,3),(5,0),(6,0)]:
                if rng.randrange(4)==0:
                    del w[e]
            if rng.randrange(2):
                w[3,7]=rng.randrange(50000)
                w[7,4]=rng.randrange(50000)
            for e in w:
                if e[0]!=4:
                    w[e]+=rng.randrange(100)
            w[3,2]=rng.randrange(1,10)*U//10
        test(p,w,0,1)
    print("structured",dict(stats))
    assert all(stats[s] for s in ['equal','negative_walk_gap','direct_failed',
                                  'trim_start','trim_end','erase','split'])
    stats.clear()
    for i in range(500):
        n=rng.choice([6,7,8])
        p=[q]+[rng.randrange(25) for _ in range(n-2)]+[3*U]
        w={}
        for a in range(n):
            for b in range(n):
                if a!=b and rng.randrange(10)<3:
                    w[a,b]=rng.choice([0,100*q,2*U,rng.randrange(100)])
        for a in range(n-1):
            w[a,a+1]=rng.randrange(100)
        w[1,2]=150*q
        for a in range(1,n-1):
            if (n-1,a) in w:
                w[n-1,a]=4*U
        w[n-1,0]=-2*U
        test(p,w,0,1)
    print("random",dict(stats))


if __name__=="__main__":
    main()
