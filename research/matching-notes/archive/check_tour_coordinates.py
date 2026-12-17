"""Compare with physical matching enumeration and direct parity enumeration."""
from itertools import product
from tour_coordinates import Chart,three_check
from collections import Counter
def pairs(S):
    if not S:
        yield ()
        return
    for j in range(1,len(S)):
        yield from ((((S[0],S[j]),)+q) for q in pairs(S[1:j]+S[j+1:]))

def frames(n):
    A=tuple((i,i+1) for i in range(0,2*n,2))
    B=tuple((i,(i+1)%(2*n)) for i in range(1,2*n,2))
    for C in pairs(tuple(range(2*n))):
        try:three_check(A,B,C)
        except AssertionError:continue
        yield A,B,C

def physical(P):
    star=[[] for _ in range(2*len(P[0]))]
    for k,T in enumerate(P):
        for i,(a,b) in enumerate(T):
            star[a].append((b,k,i))
            star[b].append((a,k,i))
    def rec(S,R):
        if not S:
            yield tuple(tuple(int((k,i) in R) for i in range(len(T))) for k,T in enumerate(P))
            return
        a=min(S)
        for b,k,i in star[a]:
            if b in S:yield from rec(S-{a,b},R|{(k,i)})
    return set(rec(set(range(len(star))),set()))

def stats(P,M):
    a=[0]*(2*len(P[0]))
    for T,x in zip(P,M):
        for v,(i,j) in zip(x,T):a[i]+=v;a[j]+=v
    return a

def check(P):
    n=len(P[0])
    V=physical(P)
    chart=[Chart(P[k],P[k-2],P[k-1]) for k in range(3)]
    checks=Counter()
    L=Counter()
    bip=not any((i-j)%2==0 for i,j in P[2])
    groups={}
    for M in V:
        key=tuple(map(sum,M))
        groups.setdefault(key,[]).append(M)
    # Compare first nonzero binary moments under all three projections.
    for group in groups.values():
        orders=set()
        for t in range(3):
            masks=[sum(v<<i for i,v in enumerate(M[t])) for M in group]
            orders.add(min(m.bit_count() for m in range(1<<n) if sum((z&m)==m for z in masks)%2))
        assert len(orders)==1
        checks['layers']+=1
    for x in product((0,1),repeat=n):
        seen=set()
        for p in (0,1):
            y,z=chart[0].project(x,p)
            M=(x,tuple(y),tuple(z))
            Q=stats(P,M)
            assert all(v in (1,3) for v in Q)
            assert sum(z)%2==p
            T=tuple(map(sum,M))
            P0=tuple(v%2 for v in T)
            L[P0]+=1
            assert (sum(P0)%2==1)==(sum(x[l] for l,r,_,_ in chart[0].seq)%2==P0[0])
            assert ((M in V)==(sum(T)==n))
            if M in V:seen.add(M)
            for k in range(3):
                u,v=chart[k].project(M[k],T[k-1])
                assert tuple(u)==M[k-2] and tuple(v)==M[k-1]
                assert bool(chart[k].complete(M[k],T[k:]+T[:k]))==(M in V)
                for q in (0,4,n+1):
                    pair=chart[k].project(M[k],T[k-1],q)
                    if M in V:
                        assert pair and tuple(pair[0])==M[k-2] and tuple(pair[1])==M[k-1]
                    elif q!=n+1:
                        assert pair is None or tuple(map(tuple,pair))!=(M[k-2],M[k-1])
                checks['chart']+=1
        assert (chart[0].width(x) in (0,1))==bool(seen)
        assert seen=={M for M in V if M[0]==x}
        checks['width']+=1
    assert len(L)==(4 if bip else 8)
    assert set(L.values())=={1<<(n-1 if bip else n-2)}
    checks['graph']=1
    checks['PM']=len(V)
    checks['nonbip']=int(any((i-j)%2==0 for i,j in P[2]))
    return checks

if __name__=='__main__':
    for n in (3,5,7):
        Q=Counter()
        for j,P in enumerate(frames(n)):
            if n==7 and j>=45:break
            Q.update(check(P))
        print(n,Q)
