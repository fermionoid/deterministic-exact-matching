"""Direct tests of half_windows.py. No other local dependencies."""
from itertools import combinations,permutations
from random import Random
from collections import Counter
import half_windows as H

def loads(P,S):
    n=len(P)
    return [sum(v in S for v in (P+P)[i:i+n//2]) for i in range(n)]

def valid(P,d,S):
    return max(loads(P,S))<=d

def check(Q):
    n=len(Q)
    a=tuple(range(n))
    S=set(range(n))
    assert H.original(iter(Q))[::2]+H.original(iter(Q))[1::2]==Q
    count=0
    for d in range(1,n//2):
        allq={}
        for T in combinations(a,2*d-1):
            T=frozenset(T)
            L=loads(Q,T)
            assert list(H.window_loads(Q,T))==L
            ext=frozenset(i for i in S-T if valid(Q,d,T|{i}))
            assert H.completions(iter(Q),d,iter(T))==ext
            allq[T]=ext
            count+=1
        for p in a:
            T,x,y=H.certificate(iter(Q),d,p)
            assert len(T)==2*d-1 and p not in T
            assert x in S-T-{p} and y in S-T-{p}
            assert valid(a,d,T|{x}) and y in allq[T]
    return count

def allpins(n,d,orders):
    a=tuple(range(n))
    top=[frozenset(T) for T in combinations(a,2*d) if valid(a,d,T)]
    ext={frozenset(T):frozenset(i for i in set(a)-set(T) if valid(a,d,{*T,i}))
         for T in combinations(a,2*d-1)}
    freq=Counter()
    witness=None
    for Q in orders:
        F=[s for s in top if valid(Q,d,s)]
        h=0
        for p in a:
            T,x,y=H.certificate(iter(Q),d,p)
            assert len(T)==2*d-1 and p not in T and x!=p and y!=p
            assert x in ext[T] and y not in T and valid(Q,d,T|{y})
            actual=H.completions(Q,d,T)&ext[T]
            assert actual=={next(iter(s-T)) for s in F if T<=s}
            if actual:h+=1
        freq[h]+=1
        if not h and F and witness is None:witness=(Q,len(F),sorted(F[0]))
    print(n,d,'successful pin counts across instances',sorted(freq.items()),'all miss',witness,flush=True)

def must_fail(f,*args):
    try: f(*args)
    except (ValueError,TypeError):return
    assert False,(f,args)

class Index:
    def __init__(self,x):self.v=x
    def __index__(self):return self.v

def boundary():
    A=tuple(range(9))
    for P in [(),(0,),tuple(range(4)),(0,1,1,3,4),(-1,1,2,3,4),(0,1,2,3,5),(0,1,2,3,4.)]:
        must_fail(H.certificate,P,1)
        must_fail(H.completions,P,1,{0})
    for d,p in [(0,0),(4,0),(1,-1),(1,9),(1<<1000,0),(1,1<<1000),(1.,0),(1,0.)]:
        must_fail(H.certificate,A,d,p)
    for d,T in [(0,()),(4,range(7)),(1,()),(1,[9]),(2,[1,1,2]),(1,[0.])]:
        must_fail(H.completions,A,d,T)
    assert H.certificate(map(Index,A),Index(2),Index(5))==H.certificate(A,2,5)
    assert H.completions(map(Index,A),Index(2),map(Index,[0,2,3]))==H.completions(A,2,{0,2,3})
    assert H.completions(A,2,{1,4,7})==frozenset()
    for n in (5,9,101,65537):
        a=tuple(range(n))
        b=tuple(reversed(a))
        for d in {1,n//2-1}:
            for p in (0,n-1,n//2):
                T,x,y=H.certificate(b,d,p)
                assert x==y and p not in T and x!=p and x not in T and len(T)==2*d-1
                assert x in H.completions(a,d,T) and x in H.completions(b,d,T)
    print("boundary OK")
    print("one-pass Q and set Q",list(H.window_loads(range(5),iter([2]))),list(H.window_loads(range(5),{2})))

if __name__=='__main__':
    boundary()
    for n in (5,7):
        print(n,'direct extension inputs',sum(check(x) for x in permutations(range(n))))
    r=Random(123)
    for n in (9,11,13):
        print(n,'random orders extension inputs',sum(check(tuple(r.sample(range(n),n))) for _ in range(12)))
    for n,d in [(7,2),(9,3)]:
        allpins(n,d,((0,)+p for p in permutations(range(1,n)) if p[0]<p[-1]))
    allpins(13,4,(tuple(r.sample(range(13),13)) for _ in range(200)))

