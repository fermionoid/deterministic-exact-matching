"""Round 92: independent cycle, walk, and flow checks for cycle_semigroup."""
from collections import Counter
from itertools import product, permutations, combinations
from random import Random
from cycle_semigroup import certify,verify,free_reroute,trial,Certificate

stats=Counter()
rng=Random(9202306)


def cycles(n,arcs,k):
    A=[[] for _ in range(n)]
    for e,(i,j,c) in enumerate(arcs):
        A[i].append((j,c,e))
    def rec(first,u,used,total,path):
        for v,c,e in A[u]:
            if total+c>k:
                continue
            if v==first:
                yield used,total+c,path+(e,)
            elif v>first and not (used>>v)&1:
                yield from rec(first,v,used|(1<<v),total+c,path+(e,))
    for i in range(n):
        yield from rec(i,i,1<<i,0,())


def packs(n,arcs,k):
    by_mask={0:{0}}
    for mask,c,_ in cycles(n,arcs,k):
        for a,b in list(by_mask.items()):
            if a&mask:
                continue
            by_mask.setdefault(mask|a,set()).update(v+c for v in b if v+c<=k)
    return {(mask,c) for mask,cs in by_mask.items() for c in cs}


def walk_costs(n,arcs,k,T):
    # Repeatedly close a matrix of cost polynomials under paths ending in one more arc.
    # Start with length zero and keep only coefficients of degree <= k.
    M=[[0]*n for _ in range(n)]
    for i in range(n):
        M[i][i]=1
    useful=[(u,v,c) for u,v,c in arcs if u not in T and v not in T and c<=k]
    limit=(1<<(k+1))-1
    change=True
    while change:
        change=False
        for s in range(n):
            for u,v,c in useful:
                new=(M[s][u]<<c)&limit&~M[s][v]
                if new:
                    change=True
                    M[s][v]|=new
    return {h for h in range(k+1) if h==0 or any(M[s][s]>>h&1 for s in range(n))}


def closure(k,A):
    H={0}
    while True:
        H2=H|{z+a for z in H for a in A if z+a<=k}
        if H2==H:
            return H
        H=H2


def check(n,arcs,k):
    cert=certify(n,arcs,k)
    assert verify(arcs,cert)
    assert (n,k)==(cert.n,cert.cutoff)
    assert cert.deleted <= set(range(n))
    assert all(1<=a<=k for a in cert.tables)
    H=closure(k,cert.tables)
    assert H==set(cert.witnesses)
    assert H<={v for mask,v in packs(n,arcs,k)}
    assert walk_costs(n,arcs,k,cert.deleted)<=H
    for d,E in cert.witnesses.items():
        assert set(E)<=set(range(len(arcs)))
        assert sum(arcs[e][2] for e in E)==d
        out=Counter(arcs[e][0] for e in E)
        assert out==Counter(arcs[e][1] for e in E)
        assert all(cnt==1 for cnt in out.values())
    q=(n+1).bit_length()
    for cost,table in cert.tables.items():
        assert len(table)==4*cert.scale*q
        uses=Counter()
        for E in table:
            assert E and sum(arcs[e][2] for e in E)==cost
            tails=[arcs[e][0] for e in E]
            assert len(set(tails))==len(E)
            assert [arcs[e][1] for e in E]==tails[1:]+tails[:1]
            uses.update(tails)
        assert max(uses.values())<3*q
    stats["certificates"]+=1
    stats["number of tables"]+=len(cert.tables)
    stats["nonempty T"]+=bool(cert.deleted)
    stats["retried"]+=cert.scale>1
    return cert


def flow_truth():
    # Compare rerouting against enumeration of *permutations*, not paths.
    n=3
    E=list(product(range(n),repeat=2))
    positives=[(u,v,2+u+v) for u,v in E]
    for mask in range(1<<len(E)):
        free={a for h,a in enumerate(E) if mask>>h&1}
        arcs=positives+[(u,v,0) for u,v in sorted(free)]
        for r in range(1,n+1):
            for R in combinations(range(len(E)),r):
                P=[E[e] for e in R]
                expected=any(all(perm[i]==j for i,j in P) and
                             all(perm[i]==i or (i,perm[i]) in P or (i,perm[i]) in free
                                 for i in range(n)) for perm in permutations(range(n)))
                found=free_reroute(n,arcs,[(e,) for e in R])
                assert (found is not None)==expected
                if expected:
                    assert sorted(e for e in found if e<len(E))==list(R)
                    heads=[arcs[e][1] for e in found]
                    tails=[arcs[e][0] for e in found]
                    assert set(heads)==set(tails) and len(set(tails))==len(tails)
                stats["reroutes"]+=1
    assert free_reroute(1,[(0,0,3)],[(0,),(0,)]) is None


def cases():
    check(0,[],0)
    check(0,[],5)
    for costs in product((-1,0,1),repeat=9):
        check(3,[(e//3,e%3,c) for e,c in enumerate(costs) if c>=0],3)
    all_arcs=list(product(range(2),range(2),range(3)))
    for mask in range(1<<12):
        check(2,[a for j,a in enumerate(all_arcs) if mask>>j&1],3)
    print("small complete",dict(stats))
    for _ in range(500):
        n=rng.randint(3,8)
        arcs=[(rng.randrange(n),rng.randrange(n),rng.choice((0,0,0,1,2,3,4,2**180)))
              for _ in range(rng.randrange(1,2*n+6))]
        check(n,arcs,rng.randint(1,4))
    loops=[(v,v,1) for v in range(4)]
    assert trial(4,loops,5,1) is None
    z=check(4,loops,5)
    assert z.scale==2 and z.deleted=={0,1,2,3}
    z=check(8,[(v,v,2) for v in range(4)]+[(v,v,3) for v in range(4,8)],6)
    assert set(z.tables)=={2,3} and set(z.witnesses)=={0,2,3,4,5,6}
    print("two generators",z)
    z=check(4,[(i,i,1) for i in range(4)],4)
    assert 4 in z.witnesses
    z=check(4,[(0,1,1),(1,0,0),(3,3,2**3000)],3)
    # A mixed rerouting must replace the two intersecting original free paths.
    G=[(0,1,2),(1,2,0),(2,0,0),(2,3,1),(3,0,0),(0,2,0)]
    assert free_reroute(4,G,[(0,1,2),(3,4,5)])==(0,1,3,4)
    # Genuine positive tables on disjoint sets of nontrivial cycles, with
    # zero arcs and parallel copies. See whether any remaining cost is skipped.
    for size in (2,3):
        for c in (1,2,3):
            for copies in (4,5,6):
                vcount=copies*size
                test_arcs=[]
                for j in range(copies):
                    for t in range(size):
                        x=j*size+t
                        y=j*size+(t+1)%size
                        test_arcs.append((x,y,c if t==0 else 0))
                    if j%2:
                        test_arcs.append((j*size,j*size+1,c))
                cert=check(vcount,test_arcs,copies*c)
                assert list(cert.tables)==[c]
                assert len(cert.witnesses)==copies+1
    print("verifier untrusted n",verify([(1,1,1)],Certificate(1,1,1,{},set(),{0:()})))
    print("verifier out-of-range keys",verify([],Certificate(1,1,1,{0:[],2:[]},set(),{0:()})))


if __name__=="__main__":
    flow_truth()
    cases()
    print(dict(stats))

