"""Finite direct checks of independent flips, orbit covers and isolation."""
from collections import defaultdict,Counter
from itertools import combinations
from math import log2
from random import Random

def pm(E,n):
    incident=[[] for _ in range(n)]
    for e,(a,b,t) in enumerate(E):
        u=1<<a|1<<b
        incident[a].append((u,1<<e,t));incident[b].append((u,1<<e,t))
    def rec(v,x,t):
        if not v:
            yield x,t
            return
        for z,m,k in incident[(v&-v).bit_length()-1]:
            if z&v==z:
                yield from rec(v^z,x|m,t+k)
    yield from rec((1<<n)-1,0,0)

def bits(x):
    while x:
        k=x&-x
        yield k.bit_length()-1
        x^=k

def components(E,x):
    links={}
    for i in bits(x):
        a,b,t=E[i]
        links.setdefault(a,[]).append(i)
        links.setdefault(b,[]).append(i)
    while x:
        z=0
        todo=[list(bits(x))[0]]
        while todo:
            e=todo.pop()
            if z>>e&1:continue
            z|=1<<e
            for v in E[e][:2]:todo.extend(links[v])
        yield z
        x^=z

def cycles(E,F):
    C={x:set() for x in F}
    for x,y in combinations(F,2):
        if len(list(components(E,x^y)))==1:
            C[x].add(x^y);C[y].add(x^y)
    return C

def subcubes(x,C):
    def rec(H,A):
        yield H,A
        allowed=list(A)
        for i,t in enumerate(Cx):
            if t in A or allowed and t<=allowed[-1]:continue
            if any(t&u for u in A):continue
            yield from rec(H|frozenset(z^t for z in H), A+(t,))
    Cx=sorted(C[x])
    yield from rec(frozenset([x]),())

def order(F):
    # Walk on distinct nonempty sets obtained by forcing edges.
    cur={frozenset(F)}
    masks=0
    for x in F:masks|=x
    B=[frozenset(x for x in F if x>>i&1) for i in bits(masks)]
    for j in range(len(B)+1):
        if any(len(A)%2 for A in cur):
            return j
        cur={q for A in cur for t in B if (q:=A&t) and q!=A}
    raise AssertionError

def sieved(n):
    if n<10:n=10
    while True:
        k=n*n
        a=bytearray([1])*(k+1)
        for i in range(2,n+1):
            if a[i]:a[i*i::i]=bytes(1+(k-i*i)//i)
        p=[i for i in range(2,k+1) if a[i]]
        if len(p)>=n:
            return p
        n+=n

def test_layer(E,F,stats,full=True):
    h=len(F)
    j=order(F)
    C=cycles(E,F)
    cubes={}
    s={}
    for x in F:
        allc=dict(subcubes(x,C))
        assert all(H<=F for H in allc)
        s[x]=max(len(v) for v in allc.values())
        cubes.update(allc)
    score=j-min(s.values())
    stats['layers']+=1
    if score>0:
        stats['deficit']+=1
        alpha=score/(log2(h*(1+sum(abs(w) for u,v,w in E)))-j)
        if alpha>stats['alpha']:
            stats['alpha']=alpha
            stats['best']=(E,h,j,min(s.values()),max(s.values()))
    assert h>=2**j
    if not full:return
    for K in sorted({1,2,3,(h+(1<<min(s.values()))-1)//2**min(s.values())}):
        U={x for x in F if 2**s[x]*K>=h}
        reps={}
        for H,A in sorted(cubes.items(),key=lambda u:-len(u[0])):
            if len(H)*K>=h and all(2*K*K*len(H&G)<h for G in reps):
                reps[H]=A
        assert len(reps)<=2*K
        cover={}
        for A in reps.values():
            rem=set(F)
            while rem:
                x=next(iter(rem))
                J=tuple(z for z in A if z in C[x])
                H={x}
                for z in J:H|={y^z for y in H}
                assert H<=rem
                rem-=H
                if 2*K*K*len(H)>=h:cover[frozenset(H)]=J
        assert len(cover)<=4*K**3
        assert set().union(*cover.keys())>=U
        stats['covers']+=1
        if h-len(U)>K:continue
        for x in F-U:cover[frozenset([x])]=()
        # Find the first good prime deterministically. The proof's full
        # candidate list is not constructed explicitly in this small test.
        def score(x,p):return sum(pow(2,i,p) for i in bits(x))
        for pi,p in enumerate(primes):
            if all(sum(score(x,p)==min(map(lambda u:score(u,p),H)) for x in H)==1 for H in cover):break
        else:raise AssertionError
        assert pi<len(E)**2*len(cover)+1
        low=min(score(x,p) for x in F)
        T=[x for x in F if score(x,p)==low]
        assert len(T)<=len(cover)
        for qi,q in enumerate(primes):
            if len({score(x,q) for x in T})==len(T):break
        else:raise AssertionError
        assert qi<len(E)*len(cover)**2+1
        stats['isolated']+=1

def trial(size):
    rng=Random(2258)
    stats=Counter()
    for g in range(size):
        k=rng.randint(2,8)
        E=[]
        for i in range(rng.randint(2,4)):
            order=list(range(2*k))
            if g%2:rng.shuffle(order)
            else:order=list(range(k))+rng.sample(range(k,2*k),k)
            for a,b in zip(order,order[k:]):
                E.append((*sorted([a,b]),rng.randrange(2) if g%3 else 0))
        E=list(dict.fromkeys(E))
        layers=defaultdict(set)
        for x,t in pm(E,2*k):layers[t].add(x)
        for F in layers.values():
            if len(F)>95:continue
            test_layer(E,F,stats,full=(g<400 and len(F)<40))
    print(stats)
if __name__=='__main__':
    import sys
    primes=sieved(50)
    trial(int(sys.argv[1]))
