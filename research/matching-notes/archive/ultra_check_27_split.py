"""Audit all recursively occurring (k+1)-cuts, without using the solver."""
from itertools import combinations
from functools import lru_cache
from collections import Counter
from ultra_check_27_pin import adj,parts,cut,pm,bits


def cycle(n,start=0):return [(start+i,start+(i+1)%n) for i in range(n)]


def full(n,start=0):return list(combinations(range(start,start+n),2))


def match(U):
    if not U:
        yield []
        return
    x=min(U)
    for y in sorted(U-{x}):
        for P in match(U-{x,y}):yield [(x,y)]+P


def family():
    for n in (6,8):
        yield n,cycle(n)
        yield n,[(i,i+1) for i in range(0,n,2)]
        yield n,cycle(n-2)+[(n-2,n-1)]*2
    yield 8,cycle(4)+cycle(4,4)
    yield 8,cycle(8)+[(i,i+4) for i in range(4)]
    yield 8,full(4)+full(4,4)
    yield 8,[(0,2),(0,2),(0,4),(1,4),(1,6),(1,6),(2,5),(3,5),(3,6),(3,7),(4,7),(5,7)]
    yield 10,cycle(10)
    yield 10,cycle(4)+cycle(6,4)
    yield 10,[(i,(i+1)%5) for i in range(5)]+[(i+5,(i+2)%5+5) for i in range(5)]+[(i,5+i) for i in range(5)]


def far(D,M):
    x={tuple(sorted(e)) for e in D}
    return sum(1<<j for j,e in enumerate(M) if tuple(sorted(e)) not in x)


@lru_cache(None)
def width(A):
    # Independent exact elimination order computation for tiny graphs.
    n=len(A)
    if not n:return -1
    lower=min(v.bit_count() for v in A)
    best=n-1
    for x,N in enumerate(A):
        if best<=lower:break
        if N.bit_count()>=best:continue
        B=[]
        for j,row in enumerate(A):
            if j==x:continue
            if N>>j&1:row=(row|N)&~(1<<j)
            B.append((row&((1<<x)-1))|((row>>(x+1))<<x))
        best=min(best,max(N.bit_count(),width(tuple(B))))
    return best


def shore(D,M,S):
    # Keep S, contract its complement to last vertex. Return old edge indices.
    q={x:i for i,x in enumerate(bits(S))}
    edges=[];ids=[]
    for e,(u,v) in enumerate(D+M):
        a,b=q.get(u,len(q)),q.get(v,len(q))
        if a!=b:edges.append((a,b));ids.append(e)
    d=sum(x<len(D) for x in ids)
    return tuple(edges[:d]),tuple(edges[d:]),ids


def pull(mask,ids):return sum(1<<ids[j] for j in bits(mask))


counts=Counter()
@lru_cache(None)
def audit(D,M):
    n=2*len(M);U=(1<<n)-1
    A=adj(n,D)
    c=len(parts(A,U))
    k=2*len(D)//n
    assert all(sum(u in e for e in D)==k for u in range(n))
    assert {x for e in M for x in e}==set(range(n))
    assert min(cut(D,S) for S in range(1,U,2) if S.bit_count()%2)>=k
    P=pm(n,D+M)
    F=far(D,M)
    W=width(tuple(A))
    for S in range(1,U,2):
        if not (1<S.bit_count()<n-1 and S.bit_count()%2):continue
        if cut(D+M,S)!=k+1:continue
        counts['cuts']+=1
        assert cut(D,S)==k and cut(M,S)==1
        cross=sum(1<<i for i,(u,v) in enumerate(D+M) if (S>>u^S>>v)&1)
        if any((x&cross).bit_count()>1 for x in P):counts['not tight']+=1
        for X in [S,U^S]:
            if len(parts(A,U^X))>1:counts['disconnected contracted shore']+=1
            d,m,ids=shore(D,M,X)
            e,l,jds=shore(D,M,U^X)
            assert len(parts(adj(len(m)*2,d),(1<<(2*len(m)))-1))<=c
            assert width(tuple(adj(2*len(m),d)))<=W
            R=pull(far(d,m)<<len(d),ids)
            assert R & ~(F<<len(D))==0
            PM=[pull(p,ids) for p in pm(len(m)*2,d+m)]
            oppositeD=[pull(p,jds) for p in pm(len(l)*2,e)]
            oppositeM=pull(((1<<len(l))-1)<<len(e),jds)
            picked={}
            for h in bits(cross):
                if h<len(D):
                    picked[h]=next(z for z in oppositeD if z>>h&1)
                else:
                    picked[h]=oppositeM
                assert picked[h]&cross==1<<h
            for p in PM:
                assert (p&cross).bit_count()==1
                h=next(bits(p&cross))
                inside=picked[h]^(1<<h)
                q=p|inside
                assert not p&inside and q in P and (p&R)==(q&R)
                if p==pull(((1<<len(m))-1)<<len(d),ids):
                    assert q==((1<<len(M))-1)<<len(D)
                counts['lifted PM']+=1
            audit(d,m)


if __name__=='__main__':
    for n,D in family():
        for M in match(set(range(n))):
            audit(tuple(D),tuple(M))
    print(dict(counts),audit.cache_info())
