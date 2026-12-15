"""Enumerate exceptional switches from the definition. Project by original edge IDs."""
from ultra_check_45_cone import mask,indices,pms,lattice,cut,row,dot
from functools import lru_cache
from itertools import combinations
from random import Random
from collections import Counter

def pairing(U):
    if not U:yield ();return
    a=U[0]
    for j in range(1,len(U)):
        for rest in pairing(U[1:j]+U[j+1:]):
            yield ((a,U[j]),)+rest

def cross(e,f):
    a,b=sorted(e)
    x,y=f
    return (a<x<b)!=(a<y<b)

def tree(D):
    if not D:return False
    k=len(D)
    p=list(range(k))
    def find(x):
        while x!=p[x]:x=p[x]
        return x
    count=0
    for i in range(k):
        for j in range(i):
            if not cross(D[i],D[j]):continue
            a,b=find(i),find(j)
            if a==b:return False
            p[a]=b;count+=1
    return count==k-1

@lru_cache(None)
def switches(D):
    out=set()
    for i,j in combinations(range(len(D)),2):
        a,b=D[i];c,d=D[j]
        left=[e for u,e in enumerate(D) if u not in (i,j)]
        if tree(left+[(a,c),(b,d)]) or tree(left+[(a,d),(b,c)]):
            out.add((i,j))
    return frozenset(out)

def local_rule(D):
    out=set()
    for a,b in D:
        a,b=sorted((a,b))
        L=sorted((z,i) for i,e in enumerate(D) if cross((a,b),e) for z in e if a<z<b)
        for (_,i),(_,j) in zip(L,L[2:]):out.add(tuple(sorted((i,j))))
    return out

def enumerate_trees(k):
    return [D for D in pairing(tuple(range(k*2))) if tree(D)]
def interval_audit(k):
    allD=enumerate_trees(k);count=0;exc=0
    for D in allD:
        X=switches(D);exc+=len(X)
        assert X==local_rule(D)
        n=2*k
        for l in range(1,n,2):
            for s in range(n):
                hits=[int((a-s)%n<l)+int((b-s)%n<l) for a,b in D]
                if hits.count(1)!=1:continue
                count+=1
                ids=[j for j,r in enumerate(hits) if r]
                pos=lambda a:min(l,(a-s)%n)
                B=tuple((pos(D[j][0]),pos(D[j][1])) for j in ids)
                assert tree(B)
                assert all((ids[i],ids[j]) in X for i,j in switches(B))
    print('k trees exceptions contractions',k,len(allD),exc,count)
    return allD

def ordinary(w,E,n,cross):
    # Actual contracted perfect matching by degrees, including the new point.
    degree=Counter()
    for j in indices(w):
        for x in E[j]:degree[x if n>>x&1 else -1]+=1
    return degree==Counter(list(indices(n))+[-1]) and (w&cross).bit_count()==1

def instantiate(D,walks):
    k=len(D);d=2*k;f=max([-1]+[i for path in walks for i,_ in path])+1
    n=d+2*f
    E=[(i,(i+1)%d) for i in range(d)]+[(d+2*i,d+2*i+1) for i in range(f)]
    F=mask(range(d,d+f))
    C=mask(range(d))
    A=[]
    def use(x,y):
        if (y,x) in E:return E.index((y,x))
        if (x,y) not in E:E.append((x,y))
        return E.index((x,y))
    for (a,b),path in zip(D,walks):
        p=a;M=F
        for i,t in path:
            left=d+2*i+t;right=left^1
            M^=1<<(d+i)
            M|=1<<use(p,left);p=right
        M|=1<<use(p,b)
        A.append(M)
    return n,E,C,F,A

def geometry(D,W,stats,expect=True):
    n,E,C,F,A=instantiate(D,W)
    k=len(D);m=len(E);d=2*k
    assert all(not ((F^A[i])&(F^A[j])&F) for i,j in switches(D))==expect
    assert all(a&b==0 for a,b in ((C,T) for T in A))
    def rhs(h,base,cycle,active):
        return [h*(cycle>>j&1)+(2*h+1-len(active))*(base>>j&1)+sum(t>>j&1 for t in active) for j in range(m)]
    h=k*(1+F.bit_count())+1
    r=2*h+1
    b=rhs(h,F,C,A)
    large=rhs(10**45+1,F,C,A)
    assert min(b)>0
    assert all(sum(b[j] for j,e in enumerate(E) if x in e)==r for x in range(n))
    # A d-tight cut splits one F edge, or a cyclic interval and no F edge.
    U=(1<<n)-1
    fs=[3<<(i*2+d) for i in range(F.bit_count())]
    tight=set()
    for f in fs:
        other=[q for q in fs if q!=f]
        for start in indices(f):
            for sel in range(1<<len(other)):
                S=(1<<start)+sum(other[i] for i in indices(sel))
                if S.bit_count()>1:tight.add(S)
    for l in range(1,d,2):
        for s in range(d):
            T=mask((s+i)%d for i in range(l))
            if T&1:continue
            for sel in range(1<<len(fs)):
                S=T+sum(fs[i] for i in indices(sel))
                if 1<S.bit_count()<n-1:tight.add(S)
    active=[]
    for S in tight:
        T=cut(E,S)
        v=sum(b[j] for j in indices(T))
        assert v>=r
        if v==r:active.append((S,T))
    P=pms(n,E)
    J=[p for p in P if all((p&T).bit_count()==1 for S,T in active)]
    Jrows=[row(p,m) for p in J]
    assert all(any(p>>j&1 for p in J) for j in range(m))
    assert lattice(Jrows,b)==expect and lattice(Jrows,large)==expect
    if not expect:return
    stats['cases']+=1;stats['PM']+=len(P);stats['J']+=len(J)
    stats['proper']+=len(P)>len(J)
    stats['repeated']+=any(b[j]>1 for j in range(d+len(fs),m))
    stats['long']+=any(len(w)>1 for w in W)
    stats['many_users']+=any(sum(not (a>>j&1) for a in A)>=3 for j in indices(F))
    for S,T in active:
        first=not S&C
        if first:
            assert (F&T).bit_count()==1 and all((a&T).bit_count()==1 for a in A)
        else:
            assert not F&T and sum((a&T).bit_count() for a in A)==1
        stats['one' if first else 'two']+=1
        for Y in (S,U^S):
            kept=mask(i for i,(a,q) in enumerate(E) if (Y>>a|Y>>q)&1)
            B=[v*(kept>>j&1) for j,v in enumerate(b)]
            JP={p&kept for p in J}
            assert all(ordinary(M,E,Y,T) for M in JP)
            assert lattice([row(p,m) for p in JP],B)
            if first and Y==S:
                assert F&kept in JP and all(a&kept in JP for a in A)
                assert B==rhs(h,F&kept,0,[a&kept for a in A])
            else:
                ids=[i for i,(a,q) in enumerate(D) if (Y>>a|Y>>q)&1]
                assert all((A[i]&kept)==(F&kept) for i in range(k) if i not in ids)
                assert B==rhs(h,F&kept,C&kept,[A[i]&kept for i in ids])
                if len(ids)==1:
                    assert A[ids[0]]&kept in JP
                    stats['single']+=1
    return n

def sample():
    # Small r may have full support and still lose one of the two cycle phases.
    n,E,C,F,A=instantiate(((0,2),(1,3)),[[(0,0)],[(0,0)]])
    P=pms(n,E);S=cut(E,mask((0,1,4)))
    X=mask((0,2,4));Z=mask((1,3,4))
    assert (S&X).bit_count()==1 and (S&Z).bit_count()==3
    b=[(C>>j&1)+(F>>j&1)+sum(q>>j&1 for q in A) for j in range(len(E))]
    assert b==[1]*9 and S.bit_count()==3
    assert any((p|q|t)==(1<<9)-1 for p,q,t in combinations(P,3))
    print('small r excludes second phase',E,tuple(indices(S)))
    pool={k:interval_audit(k) for k in range(2,8)}
    rng=Random(4517)
    stats=Counter()
    for k in range(2,7):
        for it in range(110):
            D=rng.choice(pool[k])
            f=1+it%4
            W=[[] for _ in D]
            for i in range(f):
                ids=list(range(k));rng.shuffle(ids)
                chosen=set()
                for j in ids:
                    if chosen and rng.random()<0.33:continue
                    if any(tuple(sorted((j,t))) in switches(D) for t in chosen):continue
                    W[j].append((i,rng.randrange(2)));chosen.add(j)
            for w in W:rng.shuffle(w)
            geometry(D,W,stats)
    # The sole illegal sharing in this 8-circle is the exceptional pair.
    D=((0,2),(4,6),(1,5),(3,7))
    W=[[(0,0)],[(0,0)],[],[]]
    geometry(D,W,stats,False)
    n,E,C,F,A=instantiate(D,W)
    L=mask([9,10,14])
    assert switches(D)=={(0,1)}
    assert sum((p&L).bit_count() for p in A)==3
    assert [(p&L).bit_count() for p in pms(n,E)]==[0,2,0,2,0,2]
    print('safe',dict(stats),'unsafe Petersen obstruction verified')
if __name__=='__main__':sample()
