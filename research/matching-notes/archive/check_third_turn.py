"""Exact regression tests for third_turn. Run with python3.11 -B."""
from third_turn import apply, selected, wire, shift, build
from odd_permutation import edge
from itertools import product, permutations, combinations
from random import Random
from collections import Counter

def inv(p):
    q=[0]*len(p)
    for i,j in enumerate(p): q[j]=i
    return tuple(q)

def minors(C):
    if not C:return 1
    if len(C)==1:return C[0][0]
    return sum((-1)**i*x*minors(tuple(row[:i]+row[i+1:] for row in C[1:])) for i,x in enumerate(C[0]))

def powers():
    stats = Counter()
    rng=Random(9052)
    for n in [3,5,7,9,15]:
        for p in (permutations(range(n)) if n<=5 else (tuple(rng.sample(range(n),n)) for _ in range(28))):
            q=inv(p)
            C=[apply(p,[int(i==j) for i in range(n)]) for j in range(n)]
            assert all(a in {-1,0,1} for row in C for a in row)
            if n<=5:
                for k in range(n+1):
                    for S in combinations(range(n),k):
                        for W in combinations(range(n),k):
                            d=abs(minors([tuple(C[i][j] for j in W) for i in S]))
                            assert d&(d-1)==0
                            stats['minors']+=1
            for x in (product(range(2),repeat=n) if n<10 else (tuple(rng.choices((0,1),k=n)) for _ in range(150))):
                y=apply(p,x)
                a,b=[0]*n,[0]*n
                for i in range(n):
                    a[p[i]]+=x[i];a[p[(i+1)%n]]+=x[i]
                    b[i]+=y[i];b[(i+1)%n]+=y[i]
                assert a==b and sum(x)==sum(y) and apply(q,y)==x
                gap=sum(u*u for u in y)-sum(x)
                assert gap>=0 and (gap==0)==(not set(y)-{0,1})
                s=apply(p,tuple(1-2*u for u in x))
                assert sum(u*u for u in s)==n+4*gap
                stats['cube']+=1
    return stats

def verify_walks(h,U,V,t):
    order=wire(h,U,V,t)
    p=shift(order)
    n=len(p)
    assert n%2 and len(set(order))==n and all(p[i]!=i and p[p[p[i]]]==i for i in range(n))
    assert all(len(set(e))==2 for e in U+V)
    new = {i for i,(a,j) in enumerate(order) if j>=h}
    seen=set()
    for q in (tuple(range(n)),p,tuple(p[p[i]] for i in range(n))):
        E={edge(q[i-1],q[i]) for i in range(n)}
        assert len(E)==n and not E&seen
        seen |= E
    q=inv(p)
    R=[[(i-1)%n,(i+1)%n] for i in range(n)]
    L=[[p[(q[i]-1)%n],p[(q[i]+1)%n]] for i in range(n)]
    for i in range(n):
        for r,W in [(R,U),(L,V)]:
            if order[i][0]==0 and order[i][1]<h:
                u=order[i][1]
                assert {order[j][1] for j in r[i] if j not in new}=={v if a==u else a for a,v in W if u in (a,v)}
    for i in new:
        nxt={i}
        for j in range(t//2):
            nxt={b for z in nxt for a in R[z] for b in L[a]}
            assert i not in nxt
    return n

def run():
    print(powers(),flush=True)
    rnd=Random(1947)
    total=regions=ct=0
    for h in [1,3,5,7,9]:
        for t in [2,4,6,8]:
            for _ in range(3):
                a,b=rnd.sample(range(h),h),rnd.sample(range(h),h)
                U=tuple(edge(i,j) for i,j in zip(a,a[1:]) if rnd.randrange(3))
                V=tuple(z for z in (edge(i,j) for i,j in zip(b,b[1:])) if z not in U and rnd.randrange(3))
                total+=verify_walks(h,U,V,t)
                ct+=1
    print('padded',ct,'positions',total,flush=True)
    cases=[(0,[],0,[()]),(1,[],0,[]),(2,[(0,1,1),(1,0,1),(0,0,0)],1,[(0,),(1,)]),
           (2,[(0,1,0)],1,[]),(4,[(0,1,1),(2,3,1),(0,3,1),(1,2,1)],2,[(0,1),(2,3)]),
           (4,[(0,1,1),(2,3,0),(0,3,0),(1,2,1)],1,[(0,1),(2,3)])]
    for n,E,r,ans in cases:
        R=build(n,E,r)
        assert all(R.p[R.p[R.p[i]]]==i and R.p[i]!=i for i in range(len(R.p)))
        for J in ans:
            X=R.lift(J)
            assert len(X)==R.d
            Y=selected(R.p,X)
            assert len(Y)==R.d and not set(X)&set(Y)
            assert R.recover(X)==J
            regions+=1
        print(n,len(E),r,len(R.p),len(ans))
    print('roundtrips',regions)
if __name__=='__main__':run()
