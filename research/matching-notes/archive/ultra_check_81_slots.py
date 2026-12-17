"""Independent exhaustive descriptors, canonical reconstruction, and API checks."""
from itertools import combinations, permutations, product
from collections import Counter
from math import comb, prod, factorial
from random import Random
import blue_slots as S


def profile_tests():
    def recover(A,start):
        if len(A)==1:
            assert A==((),)
            return 0
        assert A[0]
        split=A[0][-1]-start
        assert 0<split<len(A)
        return (recover((A[0][:-1],)+A[1:split],start),
                recover(A[split:],start+split))
    count=0
    for m in range(1,11):
        words=S.profiles(m)
        tops={recover(A,0) for A in words}
        assert len(words)==len(tops)==comb(2*m-2,m-1)//m
        count+=len(words)
    print("profiles",count)


def pm(n,E):
    # Direct edge-set definition. No algebra, no tree decomposition.
    for ids in combinations(range(len(E)),n//2):
        if len({v for i in ids for v in E[i][:2]})==n:
            yield ids


def check_api(n,E,ks,validate):
    feasible={sum(E[e][2] for e in ids) for ids in pm(n,E)}
    for k in ks:
        answer=S.decide(n,E,k)
        assert answer==(k in feasible),(n,E,k,answer)
        if validate:
            edgeids=S.witness(n,E,k)
            assert (edgeids is not None)==answer
            if answer:
                assert len(set(edgeids))==len(edgeids)==n//2
                assert all(0<=i<len(E) for i in edgeids)
                assert sum(E[i][2] for i in edgeids)==k
                assert len({v for i in edgeids for v in E[i][:2]})==n


def test_api():
    n=4
    universe=[(*e,c) for e in combinations(range(n),2) for c in (0,1)]
    for m in range(1<<len(universe)):
        E=[e for i,e in enumerate(universe) if (m>>i)&1]
        check_api(n,E,range(3),m%127==0)
    rng=Random(8104)
    check_api(0,[],[-1,0,1],True)
    assert not S.decide(10**100,[(0,1,0)],1)
    assert not S.decide(3,[(0,1,0),(1,2,1)],1)
    for _ in range(120):
        n=rng.choice([2,4,6])
        E=[(rng.randrange(n),rng.randrange(n),rng.randrange(2))
           for j in range(rng.randint(n//2,5 if n==6 else 3*n))]
        E+=[E[0],(E[-1][1],E[-1][0],E[-1][2]),(E[0][1],E[0][0],1-E[0][2])]
        check_api(n,E,range(n//2+1),True)
    print("API: 4096 coloured 4-vertex graphs, 120 multigraphs and edge cases")


def inversions(seq):
    return (-1)**sum(a>b for i,a in enumerate(seq) for b in seq[i+1:])


def canonical(T,idxs):
    # Independently suppress unary nodes. A region is usable iff the real
    # chosen blue subset equals its winner, with the actual two states.
    R=T.reg
    m=R.m
    blue=[x for x in idxs if x<m]
    red=[x-m for x in idxs if x>=m]
    mask=sum(1<<e for e in blue)
    markers=[m+v for r in red for v in T.red[r]]
    marks=sum(1<<e for e in markers)
    used=set(blue+markers)
    score=sum(R.scores[e] for e in used)
    selected=[]
    for i,L in enumerate(R.leaves):
        U=sum(R.items[e] for e in used if (1<<e)&L)
        selected.append(R.cover[i].index(U))
    words=[]
    regions=[]
    def descend(i):
        a=i
        while a>=R.N:
            x,y=R.child[a]
            if (marks&R.leaves[x]) and (marks&R.leaves[y]): break
            a=x if (marks&R.leaves[x]) else y
        winner=R.entry(i,a,selected[i],selected[a])
        assert winner is not None
        regions.append(winner[1]==mask&R.leaves[i]&~R.leaves[a])
        if a<R.N:
            assert a in markers
            words.append(a-m)
            return
        descend(x)
        descend(y)
    descend(R.root)
    assert len(regions)==2*len(markers)-1 and sorted(m+v for v in words)==sorted(markers)
    canonical_order=tuple(sorted(red,key=lambda j:words.index(T.red[j][0])))
    edgeword=[v for e in idxs for v in (T.blue+T.red)[e]]
    return (mask,tuple(red),score,inversions(edgeword),all(regions),canonical_order)


def audit(n,B,R,k,tree,stats,compare):
    T=S.Templates(n,B,R,k,tree)
    m=len(B)
    edges=B+R
    actions=[canonical(T,H) for H in pm(n,edges) if sum(i>=m for i in H)==k]
    if actions:
        peak=max(x[2] for x in actions)
        assert all(x[4] for x in actions if x[2]==peak)
    jobs=list(T.jobs())
    A=factorial(k)*sum(prod(max(map(len,s.values())) for s in slots) for _,slots in jobs)
    count=Counter()
    correct=Counter()
    primes=(0,1,2,5)
    for j,job in enumerate(jobs):
        sign,slots=job
        want={p:Counter() for p in primes}
        for w,(mask,red,sc,sig,valid,order) in enumerate(actions):
            for choice in permutations(red):
                rows=[slot.get(r,()) for slot,r in zip(slots,choice)]
                for selected in product(*rows):
                    count[w]+=1
                    s=sign*sig*prod(t[0] for t in selected)
                    Z=sum(t[1] for t in selected)-mask
                    assert abs(Z)<1<<T.bound
                    if Z==0:
                        assert valid and s==1 and choice==order,(n,B,R,k,j,w,s,valid,choice,order)
                        correct[w]+=1
                    else:
                        stats["false fingerprint"]+=1
                        stats["noncanonical permutations"]+=choice!=order
                        stats["p2 error"]+=Z%2==0
                    for p in primes:
                        if Z==0 or (p and Z%p==0):
                            want[p][sc]+=s
        if compare:
            for p in primes:
                expected={s:x for s,x in want[p].items() if x}
                try:
                    got=T.evaluate(job,p)
                except S.WidthExceeded:
                    assert p==0
                    stats["exact overflows"]+=1
                    continue
                assert got==expected,(B,R,k,job,p,expected)
                stats["Pf comparisons"]+=1
    for w,action in enumerate(actions):
        assert count[w]<=A and correct[w]==int(action[4]),(n,B,R,k,w,action,count[w],A,correct[w])
        stats["valid"]+=action[4]
        stats["ineligible"]+=not action[4]
    stats["games"]+=1
    stats["jobs"]+=len(jobs)
    stats["descriptors"]+=sum(count.values())
    stats["matching count"]+=len(actions)


def descriptor_tests():
    stats=Counter()
    V=list(combinations(range(4),2))
    for mask in range(64):
        B=[e for i,e in enumerate(V) if mask>>i&1]
        for k in (1,2):
            audit(4,B,V,k,None,stats,True)
    rng=Random(8105)
    for _ in range(70):
        n=6
        V=list(combinations(range(n),2))
        rng.shuffle(V)
        B=V[:rng.randrange(2,7)]
        R=rng.sample(V,rng.randrange(4,9))
        items=list(range(n+len(B)))
        while len(items)>1:
            a=items.pop(rng.randrange(len(items)))
            b=items.pop(rng.randrange(len(items)))
            items.append((a,b))
        k=rng.randrange(1,3)
        audit(n,B,R,k,items[0],stats,True)
    audit(6,[],list(combinations(range(6),2)),3,None,stats,True)
    audit(6,[(0,3),(1,4),(2,5)],[(0,1),(2,3),(4,5),(1,2),(0,4),(3,5)],3,None,stats,True)
    for tree in [None,((((0,1),(2,3)),((4,5),(6,7))),((8,9),(10,11)))]:
        audit(6,list(combinations(range(4),2)),[(4,5)],1,tree,stats,True)
    B=[(0,5),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(4,5)]
    R=[(0,3),(1,2)]
    jobs=list(S.Templates(6,B,R,2).jobs())
    naive=sum(prod(max(map(len,row.values())) for row in rows) for _,rows in jobs)
    all_orders=sum(len(a.get(0,()))*len(b.get(1,()))+len(a.get(1,()))*len(b.get(0,()))
                   for _,(a,b) in jobs)
    print("k! test: jobs, unmultiplied bound, descriptors",len(jobs),naive,all_orders)
    assert naive<all_orders<=2*naive
    audit(6,B,R,2,None,stats,False)
    print("descriptions",dict(stats))


if __name__=="__main__":
    profile_tests()
    descriptor_tests()
    test_api()

