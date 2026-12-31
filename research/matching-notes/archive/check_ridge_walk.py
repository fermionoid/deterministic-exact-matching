"""Check ridge walks against enumerated circle matchings; includes n=9."""
from collections import defaultdict, deque
from itertools import combinations, permutations
from random import Random

from ridge_walk import Order, start_ridge, labels, walk


def facets(A, d):
    e=[(1<<A[i-1])|(1<<a) for i,a in enumerate(A)]
    F=set()
    for selected in combinations(e,d):
        s=0
        for a in selected:
            if s&a:
                break
            s|=a
        else:
            F.add(s)
    return F


def ridges(F):
    C=defaultdict(int)
    for s in F:
        for i in labels(s):
            C[s^(1<<i)]|=1<<i
    return C


def dist(C, S):
    dm={s:0 for s in S}
    q=deque(dm)
    while q:
        u=q.popleft()
        for v in C[u]:
            if v in dm:
                continue
            dm[v]=dm[u]+1
            q.append(v)
    return dm


def check(A,B,d,F,CA,GA,full=False):
    G=facets(B,d)
    CB=ridges(G)
    gb=Order(B)
    GB={R:gb.gap(R) for R in CB}
    Rset=CA.keys()&CB.keys()
    assert Rset and all(GB[R][0]==CB[R] for R in Rset)
    U=defaultdict(set)
    rev=defaultdict(set)
    hit=set()
    for R in Rset:
        a,x=GA[R]
        b,y=GB[R]
        assert a==CA[R]
        for i in labels(a|b):
            s=R|(1<<i)
            for j in labels(R):
                t=s^(1<<j)
                if t in Rset:
                    U[R].add(t)
        if a&b:
            hit.add(R)
            continue
        for add,drop in ((a,y),(b,x)):
            for i in labels(add):
                for j in labels(drop):
                    t=R^(1<<i)^(1<<j)
                    assert t in U[R]
                    rev[t].add(R)
    r=min(Rset)
    assert set(dist(U,[r]))==Rset and bool(hit)==bool(F&G)
    if hit:
        h=dist(rev,hit)
    else:
        h=dist(rev,[r])
        assert all(u in rev[v] for u in Rset for v in rev[u])
    assert set(h)==Rset
    for p in range(len(A)):
        u=start_ridge(A,B,d,p)
        assert not u>>p&1 and u in Rset
    for u in (Rset if full else [r]):
        Q,z,k=walk(A,B,d,start=u)
        if hit:
            assert sum(1<<v for v in Q) in F&G and h[u]==z
        else:
            assert Q is None and k==len(Rset)
    return len(Rset),len(hit),max(h.values()) if hit else 0


def main():
    rng=Random(725)
    for n in (3,5,7,9,11,13):
        A=tuple(range(n))
        left=Order(A)
        totals=[0]*4
        maxdist=0
        for d in range(1,n//2+1):
            F=facets(A,d)
            CA=ridges(F)
            GA={r:left.gap(r) for r in CA}
            assert all(GA[r][0]==CA[r] for r in CA)
            if n<=9:
                orders=((0,)+t for t in permutations(A[1:]) if t[0]<t[-1])
            else:
                orders=(tuple(rng.sample(A,n)) for _ in range(80))
            for B in orders:
                e,f,g=check(A,B,d,F,CA,GA,full=n<=7)
                totals[0]+=1
                totals[1]+=e
                totals[2]+=f
                totals[3]+=int(f==0)
                maxdist=max(maxdist,g)
        print("D=%s layers=%s ridges=%s successful=%s negatives=%s max_distance_to_success=%s"%
              (n,*totals,maxdist),flush=True)


if __name__=="__main__":
    main()
