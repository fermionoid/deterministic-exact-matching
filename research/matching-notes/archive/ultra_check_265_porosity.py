"""Small-instance counterchecks only. Enumerates matchings and sign vectors exactly."""
from functools import lru_cache
from itertools import combinations,product
from math import comb,lcm
from collections import Counter

stats=Counter()
def PM(V):
    if not V:
        yield ()
        return
    for i in range(1,len(V)):
        for N in PM(V[1:i]+V[i+1:]):
            yield ((V[0],V[i]),)+N
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def norm(a):return dot(a,a)
def diff(a,b):return tuple(x-y for x,y in zip(a,b))
def phi(M):return sum(map(norm,M))
def energy(M,Y):return sum(norm(diff(M[a],M[b])) for a,b in Y)
def crosses(Y,S):return sum(((S>>a)^(S>>b))&1 for a,b in Y)

def moment(w,prefix,d):
    # Start with the deterministic term, then insert one unknown sign at a time.
    A=[dot(w,prefix)**j for j in range(d+1)]
    for v in w[len(prefix):]:
        if v:
            A=[sum(comb(j,i)*A[j-i]*v**i for i in range(0,j+1,2)) for j in range(d+1)]
    return A[d]

@lru_cache(None)
def project(M,verify_moments):
    n=len(M)
    k=4*(n+1).bit_length()
    p=phi(M)
    D=Counter(diff(M[i],M[j]) for i,j in combinations(range(n),2) if M[i]!=M[j])
    den={w:(8*k*norm(w))**k for w in D}
    C=lcm(p,*den.values())
    B={w:n*count*(C//den[w]) for w,count in D.items()}
    def direct(s):
        return (C//p)*sum(dot(w,s)**2 for w in M)-sum(c*dot(w,s)**(2*k) for w,c in B.items())
    def predicted(s):
        return (C//p)*sum(moment(w,s,2) for w in M)-sum(c*moment(w,s,2*k) for w,c in B.items())
    scores=[direct(s) for s in product((-1,1),repeat=n)]
    value=sum(scores)
    assert 2*value>C*len(scores)
    s=()
    if verify_moments:assert predicted(s)*len(scores)==value
    while len(scores)>1:
        mid=len(scores)//2
        l,r=sum(scores[:mid]),sum(scores[mid:])
        if verify_moments:
            assert predicted(s+(-1,))*mid==l and predicted(s+(1,))*mid==r
            stats['moment comparisons']+=2
        if l>=r:s+=(-1,);scores=scores[:mid]
        else:s+=(1,);scores=scores[mid:]
        assert 2*sum(scores)>C*len(scores)
    u=tuple(dot(w,s) for w in M)
    assert sum(u)==0 and 2*norm(u)>=p
    assert all(dot(w,s)**2<=8*k*norm(w) for w in D)
    stats['distinct projections']+=1
    return u

def test(n,Ms,verify_moments=False):
    # Ms includes separate choices with identical endpoint pairs if edges are parallel.
    ell=(n+1).bit_length()
    H=set(range(1,n//2+1))|{n+2}
    den=n
    M=tuple(tuple(n*(i==j)-1 for j in range(n)) for i in range(n))
    F=[]
    while 16*phi(M)>=den**2:
        u=project(M,verify_moments)
        for sign in (-1,1):
            order=sorted(range(n),key=lambda i:(sign*u[i],i))
            S=0
            for i,v in enumerate(order[:n//2],start=1):
                S|=1<<v
                mu=max(crosses(Y,S) for Y in Ms)
                for h in tuple(H):
                    if h*mu<i:
                        assert S.bit_count()==i<=n//2 and all(h*crosses(Y,S)<i for Y in Ms)
                        stats['cuts']+=1
                        H.remove(h)
        if not H:return
        # Select a deterministic maximum-energy matching (first at ties).
        def score(Y):return sum((u[i]-u[j])**2 for i,j in Y)
        Y=max(Ms,key=score)
        E=score(Y)
        h=min(H)
        assert norm(u)<=512*h**3*ell*E and E>0
        pairs={i:j for a,b in Y for i,j in ((a,b),(b,a))}
        N=tuple(tuple(x+y for x,y in zip(M[i],M[pairs[i]])) for i in range(n))
        loss=4*phi(M)-phi(N)
        assert loss==2*energy(M,Y)
        assert loss*(2**16*h**3*ell**2)>=4*phi(M)
        F.append(Y)
        assert len(F)<=2**20*h**3*ell**3
        M=N
        den*=2
    for S in range(1,(1<<n)-1):
        assert 2*sum(crosses(Y,S) for Y in F)>=min(S.bit_count(),n-S.bit_count())
    stats['families']+=len(H)
    stats['max rounds']=max(len(F),stats['max rounds'])

def all_small(n):
    E=list(combinations(range(n),2))
    masks={M:sum(1<<E.index(e) for e in M) for M in PM(list(range(n)))}
    seen=set()
    count=0
    for g in range(1<<len(E)):
        Ms=tuple(M for M,mask in masks.items() if mask&g==mask)
        if not Ms:continue
        count+=1
        if Ms in seen:continue
        seen.add(Ms)
        test(n,Ms)
    print("order",n,"graphs with PM",count,"PM families",len(seen),stats,flush=True)

def targeted(n):
    cyc=[(i,i+1) for i in range(n-1)]+[(0,n-1)]
    # Increasing-degree nonbipartite graphs; parallel edges and unused edges.
    for E in [cyc,cyc[:-1],cyc+[(0,j) for j in range(1,n-1)],
              cyc+[(0,2),(1,3),(0,1),(0,1)],list(combinations(range(n),2))]:
        Ms=[Y for Y in PM(list(range(n))) for _ in product(*(range(E.count(e)) for e in Y))]
        test(n,Ms,True)
    print('targeted',n,stats,flush=True)

if __name__=='__main__':
    for n in (2,4,6):all_small(n)
    for n in (4,6,8):targeted(n)
    # The alternatives can both hold. Repetitions can be necessary.
    for n in (6,10):
        E=[(i,i+1) for i in range(n-1)]+[(0,n-1)]
        Ms=[M for M in PM(list(range(n))) if all(e in E for e in M)]
        assert len(Ms)==2 and max(crosses(Y,(1<<(n//2))-1) for Y in Ms)==1
        assert all(2*crosses(E,S)>=min(S.bit_count(),n-S.bit_count())
                   for S in range(1<<n))==(n==6)
