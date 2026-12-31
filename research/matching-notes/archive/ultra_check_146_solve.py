"""Differential checks. Truth via a reachable-state DP and direct affine geometry."""
from collections import Counter
from itertools import combinations, product
from random import Random
import sys
import dyadic_joins as dj

rng=Random(146)
stats=Counter()
cases=Counter()
def dp(edges,q):
    # Each map value is a q-bit mask of attainable residues, keyed by boundary.
    U={0:1}
    mask=(1<<q)-1
    for a,b,w in edges:
        W=U.copy()
        z=(1<<a)^(1<<b)
        h=w%q
        for v,r in U.items():
            W[v^z]=W.get(v^z,0)|(((r<<h)|(r>>(q-h)))&mask)
        U=W
    return U
def check(n,edges,q,all_terms):
    U=dp(edges,q)
    cases['graphs_moduli']+=1
    for v in (range(1<<n) if all_terms else {rng.randrange(1<<n),rng.choice(list(U)),0}):
        truth=U.get(v,0)
        R=set(range(q)) if all_terms else {rng.randrange(q),rng.randrange(q),(truth&-truth).bit_length()-1 if truth else 0}
        for r in R:
            x=dj.solve(n,(e for e in edges),v,r+q*rng.choice([-2**400,0,2**600]),q,stats)
            cases['calls']+=1
            assert (x is not None)==bool(truth>>r&1),(n,edges,v,q,r,x)
            if x is not None:
                assert 0<=x<1<<len(edges)
                y=t=0
                for j,(a,b,w) in enumerate(edges):
                    if x>>j&1:
                        y^=(1<<a)^(1<<b)
                        t+=w
                assert v==y and (t-r)%q==0
                cases['yes']+=1

def span(z,B):
    S={z}
    for b in B:
        S|={x^b for x in S}
    return S
def rank(R):
    R=set(R)-{0}
    d=0
    while R:
        a=min(R)
        h=a&-a
        R={x^a if x&h else x for x in R}-{0}
        d+=1
    return d

def affine_test():
    # Random affine (not necessarily graphic) codes. Verify on the entire subspace.
    for _ in range(800):
        m=rng.randrange(1,15)
        dim=rng.randrange(min(m,9)+1)
        B=[]
        while len(B)<dim:
            v=rng.randrange(1<<m)
            if rank(B+[v])>len(B): B.append(v)
        off=rng.randrange(1<<m)
        C=[rng.getrandbits(180)*rng.choice([-1,1]) for j in range(m)]
        A=span(0,B)
        assert set(dj.words(off,B))=={x^off for x in A}
        q=rng.choice([4,8,16])
        t=rng.randrange(q)
        cost,u=dj.combine(off,B,C,t,q)
        def score(x,W):
            return sum(w for j,w in enumerate(W) if x>>j&1)
        assert all((score(off^x,C)-t-score(off^x,cost)+u)%q==0 for x in A)
        M=sum((w&1)<<j for j,w in enumerate(cost))
        pr={x&M for x in A}
        s=dj.small_cycle(B,M)
        assert bool(s)==any(1<=x.bit_count()<=2 for x in pr)
        if s:
            assert s in pr and s.bit_count()<=2 and any((x&s).bit_count()%2 for x in A)
            P=[x for x in A if not x&s]
            def gramrank(Q):
                return rank(sum(((x&y&M).bit_count()%2)<<j for j,y in enumerate(B)) for x in Q)
            assert gramrank(P)<gramrank(A)
        for parity in (0,1):
            W={x^off for x in A if ((x^off)&M).bit_count()%2==parity}
            w=dj.condition(off,B,M,parity)
            if w is None:
                assert not W
                continue
            z,T=w
            assert span(z,T)==W
            R=rank(sum(((x&y&M).bit_count()%2)<<j for j,y in enumerate(T)) for x in T)
            for p in (4,8):
                frame=dj.symplectic_frame(T,M,p-2)
                assert len(frame)==min(p-2,R)
                if len(frame)==p-2:
                    val=Counter(score(y,cost)%p for y in span(z,frame))
                    assert all(val[h]%2==1 for h in range(parity,p,2))
                    cases['frame_'+str(p)]+=1

def stress():
    print('recursion limit',sys.getrecursionlimit())
    probes=[
        ('large q YES', (2,[(0,1,1)],3,1,1<<1100)),
        ('large q NO', (2,[(0,1,1)],3,1+(1<<1099),1<<1100)),
        ('sparse n', (1<<70,[(0,0,1)],0,1,8)),
        ('plain dict', (2,[(0,1,1)],3,1,4,{}))]
    for title,args in probes:
        try: print(title,'returned',dj.solve(*args))
        except (RecursionError,KeyError,OverflowError) as e: print(title,type(e).__name__,e)

def main():
    affine_test()
    for q in (1,2,4,8,16,32,64):
        check(0,[],q,True)
    pairs=[(0,0),(1,1),(0,1),(0,1),(0,2),(1,2)]
    for w in product((-1,0,2),repeat=len(pairs)):
        check(3,[(x,y,h) for (x,y),h in zip(pairs,w)],8,True)
    for n in (4,5,6,7):
        for q in (4,8,16):
            check(n,[(a,b,1) for a,b in combinations(range(n),2)],q,False)
    for j in range(250):
        n=rng.randrange(1,10)
        m=rng.randrange(1,15)
        q=1<<rng.randrange(1,10)
        edges=[(rng.randrange(n),rng.randrange(n),rng.choice([0,2,-1,(1<<511)+9,-(1<<989),rng.randrange(-5000,5000)])) for _ in range(m)]
        check(n,edges,q,False)
    assert all(stats[k] for k in ('loop','pair','high','simple','no_parity'))
    print(cases)
    print(stats)
    stress()

if __name__=='__main__':
    main()
