"""Integer checks for weighted_cone, including two wrong strengthenings."""
from itertools import product, combinations
from functools import lru_cache
from random import Random
from collections import Counter

def indices(x):
    while x:
        yield (x&-x).bit_length()-1
        x&=x-1
def mask(S):return sum(1<<i for i in S)
def pms(n,E):
    adj=[[] for _ in range(n)]
    for j,(a,b) in enumerate(E):
        adj[a].append((b,j));adj[b].append((a,j))
    @lru_cache(None)
    def visit(U):
        if U==0:return (0,)
        x=next(indices(U))
        return tuple(t|(1<<j) for y,j in adj[x] if U>>y&1 for t in visit(U^(1<<x)^(1<<y)))
    return tuple(sorted(visit((1<<n)-1),key=lambda p:tuple(indices(p))))
def row(M,m):return [M>>j&1 for j in range(m)]
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def cut(E,S):return mask(j for j,(a,b) in enumerate(E) if (S>>a^S>>b)&1)
def lattice(V,target):
    # Work from last to first coordinate; the gcd pivot is the only row
    # kept with a nonzero in that column. Apply Bezout by Euclidean updates.
    V=[list(x) for x in V];b=list(target)
    for j in reversed(range(len(b))):
        cand=[x for x in V if x[j]]
        if not cand:
            if b[j]:return False
            continue
        V=[x for x in V if not x[j]]
        a=cand.pop()
        while cand:
            t=cand.pop()
            while t[j]:
                k=a[j]//t[j]
                a,t=t,[u-k*v for u,v in zip(a,t)]
            V.append(t)
        if b[j]%a[j]:return False
        k=b[j]//a[j]
        b=[u-k*v for u,v in zip(b,a)]
    return not any(b)

def twelve():
    E=[(0,1),(1,2),(2,3),(3,4),(4,10),(5,7),(6,8),(7,9),(8,5),(9,6),
       (11,5),(1,6),(2,7),(3,8),(4,9),(0,10),(10,11),(0,11)]
    P=pms(12,E)
    R=[row(p,18) for p in P]
    print('12 matchings',list(map(lambda p:tuple(indices(p)),P)))
    assert len(P)==8
    T=mask([0,4,10]); tags=mask(range(5,10))
    cheap=[i for i,p in enumerate(P) if (p&T).bit_count()==1]
    assert set(cheap)==set(range(8))-{0,3}
    assert all(sum(R[i][j] for i in cheap)==2 for j in range(18))
    assert all(sum(R[i][j] for i in [1,3,4,6])-R[0][j]==1 for j in range(18))
    c=[7*((T>>j&1)-int(0 in e))+1-R[1][j] for j,e in enumerate(E)]
    assert [i for i,p in enumerate(P) if (p&tags).bit_count()%2]==[3]
    assert [i for i,a in enumerate(R) if dot(a,c)<=0]==[1] and dot(R[1],c)==0
    print('costs', [dot(c,a) for a in R])
    for t in [0,1,2,10**70]:
        b=[1+t*x for x in R[1]]
        assert dot(b,c)==12
        assert lattice(R,b)
        assert not lattice([a for a in R if dot(a,c)<=12],b)
    return E,P

def flower():
    # Flower J5. 0..4 centres, 5..9 outer cycle, 10..19 twisted cycle.
    E=[(i,i+j) for i in range(5) for j in (5,10,15)]
    E+=[(5+i,5+(i+1)%5) for i in range(5)]+[(10+i,10+(i+1)%10) for i in range(10)]
    P=pms(20,E)
    R=[row(p,30) for p in P]
    b=[1]*30
    assert all(p&q for p in P for q in P)
    assert lattice(R,b)
    # Every omitted odd component gives a separate exposing cost against the matching.
    for p in P:
        rest=(1<<20)-1
        while rest:
            S=rest&-rest
            while True:
                T=S
                for j,(a,d) in enumerate(E):
                    if not (p>>j&1) and (S>>a|S>>d)&1:S|=1<<a|1<<d
                if S==T:break
            rest^=S
            if S.bit_count()%2:break
        assert S.bit_count()%2
        C=cut(E,S)
        assert not (C&~p) and C.bit_count()>=3
        assert min((C&q).bit_count() for q in P)>=1
    Q=[]
    H={i:set() for i in range(len(P))}
    exclusive=Counter()
    for S in range(2,1<<20,2):
        if S.bit_count()%2==0:continue
        C=cut(E,S)
        assert C.bit_count()>=3
        if C.bit_count()==3:
            assert all((C&p).bit_count()==1 for p in P)
        else:
            Q.append(C)
            for i,p in enumerate(P):
                if C&~p:continue
                exclusive[i]+=1
                for k,q in enumerate(P):
                    if k!=i and (C&~q).bit_count()<4:
                        H[i].add(k);H[k].add(i)
    print('flower PM count',len(P),'non-tight cuts',len(Q),'universal rows',0)
    def maximal(selected,available,used):
        if not available and not used:
            yield selected
            return
        for i in sorted(available):
            yield from maximal(selected|{i},available&H[i],used&H[i])
            available.remove(i);used.add(i)
    sets=list(maximal(set(),set(H),set()))
    assert len(exclusive)==len(P)
    for T in sets:
        assert lattice([a for i,a in enumerate(R) if i not in T],b)
    print('all-cost clique certificates',Counter(map(len,sets)), 'cuts per PM',Counter(exclusive.values()))
    rng=Random(4501); n=Counter()
    # Nonnegative linear combinations of edge and odd cut slacks, plus a degree shift.
    for i in range(700):
        if i<300:
            C=Q[rng.randrange(len(Q))]
            cs=[C]
            w=[0]*30
        else:
            cs=rng.sample(Q,1+i%6)
            w=[rng.randrange(-70,71) for _ in E]
        raw=[dot(w,a)+sum((C&p).bit_count() for C in cs) for a,p in zip(R,P)]
        # Subtract the true minimum from each PM.
        bound=sum(w)+sum(C.bit_count() for C in cs)-3*min(raw)
        good=[a for val,a in zip(raw,R) if val-min(raw)<=bound]
        assert lattice(good,b)
        n[len(good)]+=1
    print('flower cheap cardinalities',sorted(n.items()))
    return E,P
if __name__=='__main__':
    twelve()
    flower()
