"""Round 48: exhaust pairs of distinct Petersen graphs on the same ten vertices.
No search code from the manuscripts. No external packages or floating-point tests.
"""
from itertools import permutations, combinations
from functools import lru_cache
from collections import Counter

V=range(10)
pairs=list(combinations(V,2))
edge={(a,b):1<<i for i,(u,v) in enumerate(pairs) for a,b in [(u,v),(v,u)]}
L=list(combinations(range(5),2))
X=sum(edge[u,v] for u,v in pairs if not set(L[u]) & set(L[v]))
def bits(x):
    while x:
        b=x&-x
        yield b
        x-=b
def act(p):
    return {1<<i:edge[p[u],p[v]] for i,(u,v) in enumerate(pairs)}
def move(M,t):return sum(t[e] for e in bits(M))
def orbits():
    H=[act([L.index(tuple(sorted((p[u],p[v])))) for u,v in L]) for p in permutations(range(5))]
    assert len(H)==120 and all(move(X,h)==X for h in H)
    gens=[act([v if k==u else u if k==v else k for k in V]) for u,v in pairs]
    todo=[X]
    seen={X}
    for Y in todo:
        for t in gens:
            Z=move(Y,t)
            if Z not in seen:
                todo.append(Z)
                seen.update(move(Z,h) for h in H)
    assert len(seen)==30240 and len(todo)==283
    return todo[1:]
def pairing(U):
    if not U:
        yield 0
        return
    a,*rest=U
    for b in rest:
        for w in pairing([k for k in rest if k!=b]):
            yield edge[a,b]|w
allpm=list(pairing(V))
assert len(allpm)==945
pureX=[w for w in allpm if w & ~X==0]
assert len(pureX)==6
def verify(Y):
    U=X|Y
    D=X&Y
    rows=[w for w in allpm if w & ~U==0]
    pureY=[w for w in rows if w & ~Y==0]
    assert len(pureY)==6
    use={b:[w for w in rows if w&b] for b in bits(U)}
    @lru_cache(None)
    def split(S,T):
        # S=support, T=edges of multiplicity two
        if not S:return ()
        for w in use[S&-S]:
            if w&~S:continue
            z=split(S^(w&~T),T&~w)
            if z is not None:return (w,)+z
        return None
    basis={}
    def reduce2(a):
        while a:
            key=a&-a
            if key not in basis:break
            a^=basis[key]
        return a
    def add(a):
        x=reduce2(a)
        if x:basis[x&-x]=x
    for M in pureX+pureY+[X^Y]:add(M)
    found=0
    for M in rows:
        rest=split(U^(M&~D),D&~M)
        if rest is None:continue
        chunk=(M,)+rest
        assert len(chunk)==6 and all(sum(bool(w&b) for w in chunk)==1+bool(D&b) for b in bits(U))
        for w in chunk:add(w)
        found+=1
        if not reduce2(X):break
    split.cache_clear()
    assert found and not reduce2(X),(X,Y,found)
    return found,D.bit_count()
if __name__=='__main__':
    reps=orbits()
    counts=Counter()
    attempts=Counter()
    for Y in reps:
        t,k=verify(Y)
        counts[k]+=1
        attempts[t]+=1
    print("distinct pairs up to relabelling",len(reps),"by shared edge count",sorted(counts.items()))
    print("numbers of checked decompositions before span certificate",sorted(attempts.items()))
