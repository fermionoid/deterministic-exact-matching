"""Exact, independent round-140 checks. Edge order is the physical edge ID."""
from itertools import combinations, product
from collections import defaultdict

def matchings(n,edges,deleted=()):
    inc=[[] for i in range(n)]
    for i,(a,b,_,_) in enumerate(edges):
        inc[a].append((b,i))
        inc[b].append((a,i))
    def visit(U,w,q,S):
        if not U:
            yield w,q,frozenset(S)
            return
        a=min(U)
        for b,i in inc[a]:
            if b in U:
                yield from visit(U-{a,b},w+edges[i][2],q^edges[i][3],S+[i])
    return visit(set(range(n))-set(deleted),0,0,[])

def full_check(n,E,b,marked):
    tests=0
    for d in range(0,2*b+1,2):
        for holes in combinations(range(n),d):
            allM=sorted(matchings(n,E,holes))
            if not holes:
                best=min(w for w,q,S in allM if q==0)
                targets=[S for w,q,S in allM if q==0 and w==best]
                assert all(len(S&g)==1 for g in marked for S in targets)
                assert len(targets)==prod(len(g) for g in marked)
            for f in range(b+1):
                for ban in combinations(range(len(E)),f):
                    allowed=[(w,S) for w,q,S in allM if S.isdisjoint(ban)]
                    tests+=1
                    if not allowed:continue
                    assert len(allowed)==1 or allowed[0][0]<allowed[1][0]
                    assert all(allowed[0][1].isdisjoint(g) for g in marked)
    return tests,len(targets),best

def prod(values):
    x=1
    for y in values:x*=y
    return x

def six(t):
    E=[]
    marked=[]
    def edge(a,b,c,q):
        E.extend([(a,b,2*(c+2)+i,q) for i in (0,1)])
    for k in (0,3):
        for a,b in combinations(range(k,k+3),2):edge(a,b,0,int(k==0))
    for i in range(3):edge(i,3+(i+1)%3,3,0)
    edge(2,5,-2,0)
    for i in range(2):
        marked.append(set(range(len(E),len(E)+t)))
        E.extend([(i,i+3,12,0)]*t)
    assert full_check(6,E,1,marked)==(16*(len(E)+1),t*t,24)
    bad=list(matchings(6,E,[1,2,4,5]))
    assert len(bad)==t and len(set(w for w,q,S in bad))==1
    print('six: copies, edges, residuals, targets, after four deletions',
          t,len(E),16*(len(E)+1),t*t,len(bad))

def directed(n,b):
    # Enumerate underlying matchings only. Each nonloop has b+1 usable
    # copies, so the cheapest surviving version is well-defined.
    E=[(i,n+i,0,0) for i in range(n)]
    for i in range(n):
        for j in range(n):
            if i!=j:E.append((i,n+j,n*((j-i)%n)-(2*n-1),int(i>j)))
    threshold=n//2+1
    even=[w for w,q,S in matchings(2*n,E) if q==0]
    assert min(even)==0 and even.count(0)==1
    count=0
    for k in range(b+1):
        for T in combinations(range(n),k):
            S=set(range(n))-set(T)
            allM=sorted(matchings(2*n,E,list(T)+[i+n for i in T]))
            assert len(S)>=threshold and allM[0][0]==n*n-(2*n-1)*(n-k)<allM[1][0]
            assert not (allM[0][2]&set(range(n)))
            count+=1
    for i in range(n):
        M=sorted(matchings(2*n,E,[(i-1)%n,n+(i+1)%n]))
        assert M[0][0]==-(n-2)*(n-1)<M[1][0] and i in M[0][2]
    print('paired-only: n,b,tests,opposite-hole failures',n,b,count,n)

def one(b,t):
    # compressed verification: every nonexceptional pair admits b+1 copies.
    n=b+2
    E=[(0,n,1<<(n*n),1)]
    for i,j in product(range(n),repeat=2):
        if i or j:E.append((i,n+j,1<<(n*i+j),0))
    for k in range(b+1):
        for A,B in product(combinations(range(n),k),repeat=2):
            L=sorted(matchings(2*n,E,list(A)+[j+n for j in B]))
            assert L[0][0]<L[1][0] and 0 not in L[0][2]
    print('one: b, copies, vertices',b,t,2*n)

if __name__=="__main__":
    for t in (2,3,11):six(t)
    for n,b in [(3,0),(4,1),(5,2),(7,3)]:directed(n,b)
    for b in range(5):one(b,3)

