"""Explicit legal split trees. Checking the matching and costs needs no blossom code."""
from ultra_check_36_glue import runs,inspect
from functools import lru_cache

def word(pool,blocks):
    return tuple(-i for i in pool)+tuple(x for i in blocks for x in (i,-i))+pool[::-1]

def cut(X,I,J,F):
    # I is the plus-tight shore, auxiliary points are in reverse ID order on A.
    assert len(I)+len(J)==len(X)
    assert any(X[h:]+X[:h]==I+J for h in range(len(X)))
    assert all(i in X and -i in X for i in set(map(abs,X)))
    assert len(set(map(abs,X)))*2==len(X)
    inner=set(map(abs,I))
    outer=set(map(abs,J))
    assert inner-outer and outer-inner and inner&outer==set(F)
    assert sum(x>0 for x in I)==len(inner-outer)
    if len(X)<=20:assert (I,J,F) in inspect(X)
    A=I+F[::-1]
    B=J+tuple(-i for i in F)
    assert max(runs(A),runs(B))<=runs(X)
    assert runs(A)+runs(B)<=runs(X)+2
    return A,B

def quadratic(pool,blocks):
    X=word(pool,blocks)
    k,t=len(pool),len(blocks)
    if not k:
        assert t==2 and runs(X)==4
        return 1
    assert runs(X)==2*t+2>4
    if t>2:
        u=t//2
        A,B=cut(X,X[:k+2*u],X[k+2*u:],pool)
        assert A==word(pool,blocks[:u])
        assert B[-k:]+B[:-k]==word(pool,blocks[u:])
        return 1+quadratic(pool,blocks[:u])+quadratic(pool,blocks[u:])
    A,B=cut(X,X[1:k+4],X[k+4:]+X[:1],pool[1:])
    assert A==word(pool[1:],blocks) and runs(B)==2
    return 2+quadratic(pool[1:],blocks)

def unbounded_if_no_base(pool):
    n=len(pool)
    X=word(pool,())
    assert runs(X)==2
    if n==1:return 1
    A,B=cut(X,X[1:n+1],X[n+1:]+X[:1],pool[1:-1])
    assert A==word(pool[1:],())
    assert B[n-1:]+B[:n-1]==word(pool[:-1],())
    return 1+unbounded_if_no_base(pool[1:])+unbounded_if_no_base(pool[:-1])

if __name__=='__main__':
    for j in range(1,7):
        k=t=2**j
        nodes=quadratic(tuple(range(1,k+1)),tuple(range(k+1,k+t+1)))
        assert nodes==t*(k+1)-1
        print('quadratic',k+t,nodes)
    for n in (2,4,8,12):
        nodes=unbounded_if_no_base(tuple(range(1,n+1)))
        assert nodes==2**n-1
        print('without base',n,nodes)
