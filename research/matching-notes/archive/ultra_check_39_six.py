"""Ternary closure of a rooted word E(y) with <=2 auxiliary marks.
A colour 0,1,2 labels one bridge pair. The dummy label 3 allows a mixed singleton.
Each nonempty trace stores (first sign,last sign), coded via bits 1,2.
"""
from collections import deque,Counter,defaultdict
from itertools import product,permutations,combinations
from functools import lru_cache
C=3
ALL=range(C+1)
def single(x):return tuple(3 if x==i else 0 for i in range(C))
def flip(a):return tuple((0 if not t else {1:4,4:1,2:3,3:2}[t]) for t in a)
# traces p/p=3, n/n=2, p/n=1, n/p=4
@lru_cache(None)
def merge(a,b):
    r=[]
    for x,y in zip(a,b):
        if x and y:
            if (x>2)==bool(y%2):return None
            r.append({(True,True):3,(True,False):1,(False,True):4,(False,False):2}[bool(x%2),y>2])
        else:r.append(x or y)
    return tuple(r)
def cat(a,b,c):
    t=merge(a,b)
    return merge(t,c) if t is not None else None
def canon(S,h):
    return (h,frozenset(S))
base=canon([((),q,single(q)) for q in ALL],1)
@lru_cache(None)
def rows(A,q,rev):
    return [(p,flip(t) if rev else t) for p,r,t in A[1] if r==q]
def node(X,Y,Z,mark):
    H=set()
    roots=product(range(C),repeat=2) if mark else [(i,i) for i in ALL if i<C or X[0]!=Z[0]]
    for x,z in roots:
        for px,tx in rows(X,x,False):
            for q in ALL:
                for py,ty in rows(Y,q,True):
                    t=merge(tx,ty)
                    if t is None:continue
                    for pz,tz in rows(Z,z,False):
                        u=merge(t,tz)
                        if u is None:continue
                        p=px+py+pz+((x,z) if mark else ())
                        if any(p.count(i)>2 for i in range(C)):continue
                        H.add((p,q,u))
    return canon(H,-Y[0])
def branches(U):
    for i in range(3):
        L=[base]*3;L[i]=U
        yield node(*L,False)

def closure(seeds,limit=100000):
    Q=deque(seeds)
    seen=set();least=set()
    while Q:
        U=Q.popleft()
        if U in seen:continue
        seen.add(U)
        if any(A[0]==U[0] and A[1]<=U[1] for A in least):continue
        least={A for A in least if A[0]!=U[0] or not U[1]<A[1]}
        least.add(U)
        Q.extend(branches(U))
        if len(seen)>limit:raise RuntimeError('closure too large')
    print('closure',len(seen),len(least),flush=True)
    return least
def seed2(U):
    for A in U:
        for i in range(3):
            L=[base]*3;L[i]=A
            yield node(*L,True)
        for B in U:
            for i,j in combinations(range(3),2):
                L=[base]*3;L[i]=A;L[j]=B
                yield node(*L,False)
@lru_cache(None)
def cap(a,h,b):
    return cat(flip(single(a)),single(h),flip(single(b)))
def encode(p):
    assert len(p)==6 and all(p.count(i)==2 for i in range(3))
    return tuple(sorted(sum(1<<j for j,x in enumerate(p) if x==i) for i in range(3)))
def close(U,cv):
    good=set()
    for p,q,t in U[1]:
        # alpha, central chord c, alpha, E(c).
        if cv and q==3:continue
        for a in (0,):
            for b in (0,1):
                for h in (range(3) if cv else (q,)):
                    if not cv and q==3 and U[0]==1:continue
                    P=(a,b)+p+((h,q) if cv else ())
                    if any(P.count(i)!=2 for i in range(3)):continue
                    T=cap(a,h,b)
                    if T is None:continue
                    D=merge(T,t)
                    if D and all(x in (1,4) for x in D):good.add(encode(P))
    return frozenset(good)
def all_profiles(L,M):
    F={close(A,True) for A in L}|{close(A,False) for A in M}
    print('initial profiles',len(F),Counter(map(len,F)),flush=True)
    labelled=set()
    def move(t,s):
        return tuple(sorted(sum(1<<s[j] for j in range(6) if u>>j&1) for u in t))
    for A in F:
        if A not in labelled:
            for s in permutations(range(6)):labelled.add(frozenset(move(t,s) for t in A))
    minimal={a for a in labelled if not any(b<a for b in labelled)}
    print('labelled/minimal',len(labelled),len(minimal),Counter(map(len,minimal)),flush=True)
    from ultra_check_39_halves import pairings
    R=[tuple(sorted((1<<i)|(1<<j) for i,j in q)) for q in pairings(tuple(range(6)))]
    required={frozenset(q for q in R if not set(q).intersection(r)) for r in R}
    for X in combinations(range(1,6),2):
        H=1+sum(1<<i for i in X)
        required.add(frozenset(q for q in R if all(p&H and p&~H for p in q)))
    assert required==minimal and len(minimal)==25

    for A in minimal:
        for B in minimal:
            if not A&B:
                print('DISJOINT',A,B)
                return False
    print('All intersect',min(len(A&B) for A in minimal for B in minimal))
    return True

def certify(L,M):
    # Direct induction checks, independent of the order in which the antichain was pruned.
    def dominated(T,U):return any(A[0]==T[0] and A[1]<=T[1] for A in U)
    assert dominated(node(base,base,base,True),L)
    assert all(dominated(B,L) for A in L for B in branches(A))
    assert all(dominated(A,M) for A in seed2(L))
    assert all(dominated(B,M) for A in M for B in branches(A))
    print('growth rules rechecked',1+3*len(L)+3*len(L)*(len(L)+1)+3*len(M),flush=True)

if __name__=='__main__':
    L=closure([node(base,base,base,True)])
    print('seed count',3*len(L)*(len(L)+1))
    M=closure(seed2(L))
    certify(L,M)
    assert all_profiles(L,M)
