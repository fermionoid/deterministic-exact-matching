"""Inspect each tight cut, each ordering on each side and every pair of child covers.
The sign of a nonzero integer is its colour. Its absolute value is a chord ID.
"""
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
from sys import argv

def words(n):
    for plus in combinations(range(2*n),n):
        w=tuple(1 if i in plus else -1 for i in range(2*n))
        if all(w>=tuple(s*x for x in t[i:]+t[:i])
               for t in (w,w[::-1]) for s in (1,-1) for i in range(2*n)):
            yield w

def matchings(points,c=1):
    if not points:
        yield ()
        return
    for j in range(1,len(points)):
        for T in matchings(points[1:j]+points[j+1:],c+1):
            yield ((points[0],points[j]),)+T

def signatures(n):
    for w in words(n):
        for M in matchings(tuple(range(2*n))):
            X=[None]*(2*n)
            for i,P in enumerate(M,1):
                for j in P:X[j]=w[j]*i
            yield tuple(X)

def group_word(X,G):
    return tuple(x for x in X if abs(x) in G)

def good(X):
    return all(x*y<0 for x,y in zip(X,X[1:]+X[:1]))

def runs(X):
    return sum(x*y<0 for x,y in zip(X,X[1:]+X[:1]))

def parts(L):
    if not L:
        yield ()
        return
    a=frozenset(L[:1])
    for P in parts(L[1:]):
        yield (a,)+P
        for i,b in enumerate(P):
            yield P[:i]+(b|a,)+P[i+1:]

def all_covers(X):
    for P in parts(sorted(set(map(abs,X)))):
        if all(good(group_word(X,G)) for G in P):
            yield frozenset(P)

def inspect(X):
    N=len(X)
    n=N//2
    assert Counter(map(abs,X))=={i:2 for i in map(abs,X)}
    splits=[]
    for j in range(N):
        W=X[j:]+X[:j]
        for size in range(1,N+1):
            I,J=W[:size],W[size:]
            labels=set(map(abs,I))
            m=size-len(labels)
            p=sum(x>0 for x in I)
            if min(p,size-p)<m:return None
            if p==m and m>0 and n-size+m>0:
                F=tuple(sorted(labels.intersection(map(abs,J))))
                assert len(F)==size-2*m
                splits.append((I,J,F))
    return splits

@lru_cache(40000)
def child(Y):
    assert inspect(Y)!=None
    covers=list(all_covers(Y))
    assert covers
    return covers

def join(X,I,J,F,P,Q,parents):
    result={G for G in P|Q if not G.intersection(F)}
    for S in (P,Q):
        assert all(len(G.intersection(F))<=1 for G in S)
    for i in F:
        A,=[G for G in P if i in G]
        B,=[G for G in Q if i in G]
        assert A&B=={i}
        u=group_word(I,A)
        v=group_word(J,B)
        assert u[0]<0 and u[-1]<0 and v[0]>0 and v[-1]>0
        assert good(u+v)
        result.add(A|B)
    assert len(result)==len(P)+len(Q)-len(F)
    assert frozenset(result) in parents

examples={}
def audit(n):
    flags=Counter()
    for X in signatures(n):
        flags['checked']+=1
        Z=inspect(X)
        if Z is None:continue
        flags['valid']+=1
        parents=set(all_covers(X))
        assert parents
        if all(any(len(G)>2 for G in P) for P in parents):
            examples.setdefault('needs_more_than_two_chords_in_a_group',X)
        if Z:
            for i in range(1,n+1):
                if good(group_word(X,{i})) and not any(frozenset({i}) in P for P in parents):
                    examples.setdefault('single_peel_breaks', (X,i))
        for I,J,F in Z:
            k=len(F)
            flags['k'+str(k)]+=1
            a=I+F
            b=J+tuple(-e for e in F)
            r,r1,r2=map(runs,(X,a,b))
            assert max(r1,r2)<=r and r1+r2<=r+2
            if r>4 and max(r1,r2)==r and r1+r2==r+2 and k>0:
                examples.setdefault('sharp_run_change',(I,J,F,r,r1,r2))
            if r>4 and min(r1,r2)>4 and r1+r2==r+2 and k>0:
                examples.setdefault('two_large_children',(I,J,F,r,r1,r2))
            if not k and any(t!=X[:len(t)] and t!=X[-len(t):] for t in (I,J)):
                examples.setdefault('k0_seam',(I,J))
            As=[child(I+order) for order in permutations(F)]
            Bs=[child(J+tuple(-e for e in order)) for order in permutations(F)]
            for U,V in product(As,Bs):
                flags['orders']+=1
                for P,Q in product(U,V):
                    join(X,I,J,F,P,Q,parents)
                    flags['merges']+=1
    print(n,dict(flags),flush=True)

if __name__=='__main__':
    for n in range(1,1+int(argv[1] if len(argv)>1 else 5)):audit(n)
    for key,item in examples.items():print(key,item)
