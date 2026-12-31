"""Exercise the public interface of first_gap.py, without its test programs."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
import random, sys, traceback
import first_gap as fg

def chain(t):
    E=[(i,(i+1)%6,0) for i in range(6)]+[(0,3,1)]
    for i in range(6,6+4*t,4):
        E.extend([(i,i+1,0),(i+2,i+3,0),(i+1,i+2,1),(i+3,i,1),(0,i+1,0)])
    return 6+4*t,E,2*t

def edges_check(n,E,W,r):
    assert len(W)*2==n and all(0<=e<len(E) for e in W)
    assert sorted(v for e in W for v in E[e][:2])==list(range(n))
    assert sum(E[e][2] for e in W)==r

def reproduce():
    print('NetworkX',fg.nx.__version__,'recursionlimit',sys.getrecursionlimit())
    for n,E,r in [(1<<65,[],0),chain(500)]:
        try:
            a,g,c,W=fg.first_gap(n,E,r)
        except (RecursionError,OverflowError) as ex:
            print(n,type(ex).__name__,str(ex))
            print([(x.name,x.lineno) for x in traceback.extract_tb(ex.__traceback__)[:7]])
        else:
            if E:
                assert (a,g,c)==(0,1,1)
                edges_check(n,E,W,r)
            else:
                assert (a,g,c,W)==(None,None,0,None)
            print(n,'OK')
    print('private hungarian([[-2]])', fg.hungarian([[-2]]))
    for n,E,r in [(2,[(0,0,1)],1),(2,[(0,1,2)],0),(2,[(1,2,0)],0),(-1,[],0)]:
        try: fg.first_gap(n,E,r)
        except ValueError: pass
        else: raise AssertionError('validation')

def exact(n,E):
    # Row subsets, attainable costs, union of used IDs at each cost.
    adj=[[] for _ in range(n)]
    for i,(x,y,w) in enumerate(E):
        adj[x].append((y,w,i))
        adj[y].append((x,w,i))
    A={(0,0):0}
    for u in range(n):
        B=defaultdict(int)
        for (cols,val),ids in A.items():
            for v,w,i in adj[u]:
                if not (cols>>v)&1:
                    B[cols|(1<<v),val+w]|=ids|(1<<i)
        A=B
    vals=sorted(w for c,w in A)
    if not vals:
        return None,None,0,{}
    a=vals[0]
    g=vals[1]-a if len(vals)>1 else None
    base=A[(1<<n)-1,a]
    P=defaultdict(set)
    def rec(left,val,ids):
        if not left:
            P[val].add(ids&~base)
            return
        u=min(left)
        for v,w,i in adj[u]:
            if v in left:
                rec(left-{u,v},val+w,ids|(1<<i))
    rec(set(range(n)),0,0)
    return a,g,base,P

stats=Counter()
def check(n,E,extra=False):
    a,g,base,P=exact(n,E)
    stats['graphs']+=1
    D=fg.cover(n,E)
    if a is None:
        assert D is None
        stats['no assignment']+=1
    else:
        assert D[:2]==(a,g) and sum(1<<i for i in D[3])==base
        stats['gap' if g else 'constant']+=1
        if any(w==0 and i not in D[3] for i,w in enumerate(D[2])):
            stats['zero outside']+=1
    rr=list(range(n//2+1))
    if extra:
        rr+= [-1,2**90]
    for r in rr:
        aa,gg,c,W=fg.first_gap(n,iter(E),r)
        assert (aa,gg,c)==(a,g,len(P.get(r,()))),(n,E,r,aa,gg,c,P)
        assert (W is None)==(c==0)
        if W is not None:
            edges_check(n,E,W,r)
            assert (sum(1<<i for i in W)&~base) in P[r]
        stats['calls']+=1
        stats['positive']+=int(c>0)
        stats['projected']+=c

def run():
    check(0,[],True)
    for n in (1,2,3,4):
        E=list(combinations(range(n),2))
        for grid in product((-1,0,1),repeat=len(E)):
            check(n,[(u,v,c) for (u,v),c in zip(E,grid) if c>=0])
    # Saturated self-conjugate endpoint count and cross-component auxiliary edge.
    tight=[(0,1,0),(1,2,0),(2,0,0),(3,4,0),(4,5,0),(5,3,0),
           (6,7,0),(8,9,0),(2,6,1),(7,9,1),(8,5,1)]
    check(10,tight,True)
    assert fg.first_gap(10,tight,3)[:3]==(0,6,1)
    check(4,[(0,1,0),(0,1,0),(1,0,1),(0,1,1),(2,3,0),(2,3,1)],True)
    check(4,[(i,(i+1)%4,0) for i in range(4)]+[(0,2,1),(1,3,1)])
    check(*chain(2)[:2])
    rng=random.Random(117)
    for n in (5,6,8,10):
        for _ in range(170):
            E=[]
            if rng.randrange(2):
                E.extend((i,i+1,rng.randrange(2)) for i in range(0,n-1,2))
            for _ in range(rng.randint(n,n+5)):
                u,v=rng.sample(range(n),2)
                E.append((u,v,rng.randrange(2)))
            check(n,E)
    print(dict(stats))

if __name__=='__main__':
    reproduce()
    run()


if __name__=='__main__':
    n=1001
    R=fg.Router([(0,1,2)], [0,1],1,lambda *_:True,2*n,2)
    try:
        R.cumulant(((1,0),)*n)
    except RecursionError:
        print("private cumulant depth failure")
    try:
        next(fg.block_shapes(set(range(n)),list(range(n)),list(range(n)),set(range(n)),set(),set(),2*n))
    except RecursionError:
        print("private block_shapes depth failure")
