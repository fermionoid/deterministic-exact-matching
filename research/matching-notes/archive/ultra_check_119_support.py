"""Independent checks for allowed edges, products of projected counts and iteration."""
from collections import Counter
from math import comb,factorial
from itertools import permutations,product,combinations,combinations_with_replacement,islice
from random import Random
import first_gap as fg
from ultra_check_117_entry import edges_check,exact
rng=Random(119)
stats=Counter()

def independent(n,E):
    # Extend a row prefix, retaining the union of all IDs admitting such a prefix.
    adj=[[] for _ in range(n)]
    for i,(u,v,c) in enumerate(E):
        adj[u].append((v,i))
        adj[v].append((u,i))
    memo={0:0}
    for row in adj:
        nxt={}
        for columns,used in memo.items():
            for v,i in row:
                if not columns>>v&1:
                    z=columns|1<<v
                    nxt[z]=nxt.get(z,0)|used|1<<i
        memo=nxt
    A=memo.get((1<<n)-1,0)
    return {i for i in range(len(E)) if A>>i&1}

def check(n,E):
    allowed=set()
    d=fg.cover(n,E,allowed)
    assert allowed==independent(n,E),(n,E,allowed)
    a,g,F,P=exact(n,E)
    assert (d is None)==(a is None)
    stats['support graphs']+=1
    if d is None:
        return
    assert (d[0],d[1],sum(1<<e for e in d[3]))==(a,g,F)
    stats['allowed graphs']+=1
    stats['trimmed']+=len(allowed)<len(E)
    comp=[{v} for v in range(n)]
    for i in allowed:
        u,v,_=E[i]
        W=comp[u]|comp[v]
        for w in W:
            comp[w]=W
    p=len({min(X) for X in comp})
    if p<2:
        return
    stats['split']+=1
    stats['split odd low']+=a%2
    for r in range(n//2+1):
        aa,gg,c,W=fg.first_gap(n,E,r)
        assert (aa,gg,c)==(a,g,len(P.get(r,()))) and (W is None)==(not c)
        if c:
            edges_check(n,E,W,r)
            assert sum(1<<i for i in W)&~F in P[r]
        stats['split calls']+=1
        stats['split count']+=c

def products():
    # Each pair has two parallel blue completions and z parallel red choices.
    # Extra edges only at the first endpoint, whose mate forces the two directions.
    # Triangle-pairs each have minimum assignment cost 1, next 4, ordinary cost 2.
    for H,L,z in [(0,0,0),(1,0,0),(2,0,0),(1,1,1),(2,5,3),(3,12,2),(0,20,0),(0,80,3)]:
        E=[]
        for j in range(H):
            b=6*j
            E.extend((b+x,b+y,c) for x,y,c in [(0,1,0),(1,2,1),(0,2,0),
                       (3,4,0),(4,5,0),(3,5,0),(0,3,1),(3,0,1),(4,5,0)])
        for j in range(L):
            b=6*H+2*j
            E.extend([(b,b+1,0),(b+1,b,0)]+[(b,b+1,1)]*z)
            if j:
                E.append((b-2,b,j%2))
            if H:
                E.append((b,(j%H)*6,0))
        n=6*H+2*L
        names=list(range(n))
        rng.shuffle(names)
        E=[(names[v],names[u],c) if rng.randrange(2) else (names[u],names[v],c) for u,v,c in E]
        rng.shuffle(E)
        for r in (range(n//2+1) if n<=50 else (0,1,40,79,80)):
            a,g,c,W=fg.first_gap(n,iter(E),r)
            j=r-2*H
            correct=2**H*comb(L,j)*z**j if 0<=j<=L else 0
            gap=1 if L*z else 3 if H else None
            assert (a,g,c)==(H,gap,correct),(H,L,z,r,a,g,c,correct)
            assert (W is None)==(not c)
            if c: edges_check(n,E,W,r)
            stats['large calls']+=1
            stats['max bits']=max(stats['max bits'],c.bit_length())

def generators():
    for m in range(9):
        for A in (list(s) for j in range(6) for s in combinations(range(1,6),j)):
            for b in range(0,7):
                truth=[T for size in range(1,b+1) for T in combinations_with_replacement(A,size)
                       if sum(T)<=m]
                got=list(fg.decompose_lengths(m,A,b))
                assert got==sorted(truth)
                stats['length checks']+=1
    h=1411
    assert [len(w) for w in fg.decompose_lengths(h,[1],h)]==list(range(1,h+1))
    I=set(range(h))
    v=next(fg.block_shapes(I,list(range(h)),list(range(h)),I,set(),set(),2*h))
    assert v==tuple(((j,0),) for j in range(h))
    for n in (1410,1411):
        for yes in (True,False):
            R=fg.Router([(0,1,2)],[0,1],1,lambda *_:yes,2*n,2)
            assert R.cumulant(((1,0),)*n)==(-1)**(n-1)*factorial(n-1)*yes
    R=fg.Router([(0,1,2),(2,4,2)],list(range(6)),2,lambda *_:True,4,2)
    assert R.table(2)==R.table()==0 and R.one_template((2,),1,4)==2
    try: R.table(1)
    except AssertionError as err: assert 'one_template' in str(err)
    else: raise AssertionError('truncation accepted')

def assignment(A):
    n=len(A)
    val,row,L,R=fg.hungarian(A)
    assert sorted(row)==list(range(n))
    assert sum(L)+sum(R)==sum(A[i][j] for j,i in enumerate(row))==val
    assert all(L[i]+R[j]<=A[i][j] for i in range(n) for j in range(n))
    assert val==min(sum(A[i][j] for j,i in enumerate(p)) for p in permutations(range(n)))
    stats['grids']+=1

if __name__=='__main__':
    generators()
    for w in product([-10**70,-1,0,19,10**100],repeat=4):
        assignment([w[:2],w[2:]])
    for n in range(8):
        for _ in range(30):
            assignment([[rng.randrange(-2**120,2**120) for i in range(n)] for j in range(n)])
    for n in (4,6,8,10):
        for _ in range(240):
            E=[tuple(rng.sample(range(n),2))+(rng.randrange(2),) for _ in range(rng.randint(1,n+2))]
            if rng.randrange(2):
                E.extend((i,i+1,rng.randrange(2)) for i in range(0,n,2))
            rng.shuffle(E)
            check(n,E)
    check(8,[(0,1,0),(1,2,1),(0,2,0),(3,4,0),(4,5,0),(3,5,0),(0,3,1),
             (3,0,1),(4,5,0),(6,7,0),(6,7,1),(0,6,1)])
    products()
    print(dict(stats))

