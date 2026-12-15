"""Integer polynomial identities for the simultaneous derivative obstruction,
the layered lower bound, and the marked-cycle deletion reduction.
"""
from collections import Counter
from itertools import combinations
from random import Random

def times(*args):
    a={():1}
    for b in args:
        c=Counter()
        for x,p in a.items():
            for y,q in b.items():c[tuple(sorted(x+y))]+=p*q
        a={m:v for m,v in c.items() if v}
    return a
def add(*args):
    c=Counter()
    for a in args:c.update(a)
    return {m:v for m,v in c.items() if v}
def diff(a,u):
    return {tuple(sorted(x[:x.index(u)]+x[x.index(u)+1:])):p*x.count(u)
            for x,p in a.items() if u in x}
def shift(q,T):
    return [q[S^T] if S&T==T else {} for S in range(len(q))]
def dot(a,b):
    return add(*(times(x,y) for x,y in zip(a,b)))
def var(i):
    return {(i,):1}
def num(x):
    return {():x}

def blind(split):
    a,x,y=map(var,range(3))
    if split:
        x=times(x,var(3));y=times(y,var(4))
    f=[a,times(a,x),times(a,y),times(num(2),a,x,y)]
    l=[times(num(2),x,y),times(num(-2),y),times(num(-2),x),num(1)]
    t=[num(1),{},{},{}]
    assert all(f[i]==add(times(a,t[i]),times(x,shift(f,1)[i]),times(y,shift(f,2)[i]))
               for i in range(4))
    assert not dot(l,f) and dot(l,t) and dot(l,shift(f,1)) and dot(l,shift(f,2))
    assert all(not dot(l,[diff(v,i) for v in f]) for i in range(5 if split else 3))
    assert dot(l,[diff(diff(v,1),2) for v in f])
    if split:
        # Free return weight not absorbed into the initial colored arc variable.
        assert dot(l,[times(var(3),v) for v in shift(f,1)])
        assert dot(l,[times(var(4),v) for v in shift(f,2)])
    print("blind split, first derivatives zero",split,5 if split else 3)

def layers(k):
    n=2**k
    t=[num(1)]+[{}]*(n-1)
    l=[times(*(times(num(-1),var(i)) for i in range(k) if not S>>i&1))
       for S in range(n)]
    count=0
    for i in range(k):
        f=[{} for _ in range(n)]
        f[0]=var(k+i)
        f[1<<i]=times(var(i),var(k+i))
        for S in range(n):
            F=dot(l,shift(f,S))
            assert bool(F)==bool(S>>i&1)
            if not F:
                assert dot(l,shift(t,S))
                assert dot(l,shift(f,S|1<<i))
                count+=1
    assert count==k*2**(k-1)
    return count

def subsets(V):
    for s in range(len(V)+1):
        for c in combinations(V,s):yield set(c)
def hits(n,E,k):
    # enumerate every simple cycle (including loops) by its vertex set
    cycles=set()
    def dfs(a,u,P,f):
        for x,v,c in E:
            if x!=u or c>k:continue
            if v==a and f+c>0:cycles.add(frozenset(P))
            if v not in P and v>=a:dfs(a,v,P|{v},f+c)
    for a in range(n):dfs(a,a,{a},0)
    return cycles
def reductions():
    rng=Random(10201)
    for _ in range(350):
        n=rng.randrange(1,8);k=rng.randrange(4)
        E=[(rng.randrange(n),rng.randrange(n),rng.randrange(6)) for i in range(rng.randrange(1,19))]
        C=hits(n,E,k)
        H={u for u,v,c in E if 0<c<=k and u==v}
        D={}
        for u,v,c in E:
            if c<=k and u!=v and not {u,v}&H:D[u,v]=max(c,D.get((u,v),0))
        C2=hits(n,[(u,v,c) for (u,v),c in D.items()],k)
        def opt(C,H):
            return next(i for i in range(n+1)
                        if any(len(Y)==i and all((H|Y)&s for s in C) for Y in subsets(range(n))))
        actual=opt(C,set())
        left=opt(C2,H)
        assert actual==len(H)+left
        while left:
            v=next(v for v in range(n) if v not in H and opt(C2,H|{v})<=left-1)
            H.add(v);left-=1
        assert len(H)==actual and all(s&H for s in C)
    print("marked-cycle tests",350)

if __name__=="__main__":
    blind(False);blind(True)
    print("number exceptional, k=1..8",[layers(k) for k in range(1,9)])
    reductions()

