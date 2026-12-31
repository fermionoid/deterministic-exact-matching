"""Independent small graph checks, with no imports from the submission.
Masks for physical edges, path phases and GF(2) monomials are zero-based."""
from collections import Counter,defaultdict
from itertools import combinations,product,permutations
from math import prod
from random import Random
rng=Random(164)
count=Counter()
def bits(x):
    while x:
        e=x&-x
        yield e.bit_length()-1
        x-=e
def pm(E,n):
    adj=[[] for i in range(n)]
    for i,(a,b,c) in enumerate(E):adj[a].append((b,1<<i))
    def gen(S,M):
        if not S:
            yield M
            return
        a=next(bits(S))
        for b,mask in adj[a]:
            if S>>b&1:
                yield from gen(S^(1<<a)^(1<<b),M|mask)
    return list(gen((1<<n)-1,0))
def wt(E,M):
    return sum(E[i][2] for i in bits(M))
def expand(masks):
    P=set()
    for M in masks:
        x=M
        while True:
            P^={x}
            if x==0:break
            x=(x-1)&M
    return P
def low(P):
    j=min(map(int.bit_count,P))
    return j,{x for x in P if x.bit_count()==j}
def high(P):
    D={x:sum(i+1 for i in bits(x))for x in P}
    l=max(D.values())
    return l,{x for x in P if D[x]==l}
def grouping(E,n,M):
    A=[set()for _ in range(n)]
    support=set().union(*(set(bits(x)) for x in M))
    for i in support:
        for v in E[i][:2]:A[v].add(i)
    bound=prod(len(s)for s in A if len(s)>2)
    g=[];cycles=set();fixed=0
    while support:
        f=min(support)
        C={f};Q=[f]
        for i in Q:
            for v in E[i][:2]:
                if len(A[v])==2:
                    for j in A[v]-C:C.add(j);Q.append(j)
        support-=C
        ends=[v for i in C for v in E[i][:2] if len(A[v])!=2]
        if any(len(A[v])==1 for v in ends):
            assert len(C)==1 and all(len(A[v])==1 for v in ends)
            fixed|=1<<f
            continue
        if not ends:
            cycles.add(len(g))
            assert len(C)%2==0
        else:assert len(ends)==2 and ends[0]!=ends[1]
        mask=sum(1<<i for i in C)
        v=M[0]&mask
        assert {v,mask^v}=={x&mask for x in M}
        g.append((v,mask^v))
    return g,cycles,fixed,bound

def test_layer(E,n,d,M,show=False):
    count['nonempty layers']+=1
    G,cycles,fixed,A=grouping(E,n,M)
    z=len(G)
    bb=sum(1<<i for i in range(z) if i not in cycles)
    X={sum(1<<i for i,(u,v) in enumerate(G) if x&(u|v)==v) for x in M}
    branches={x&bb for x in X}
    assert len(X)==len(M) and len(branches)<=A
    if bb and cycles:count['mixed layers']+=1
    if fixed:count['isolated']+=1
    if any((u|v).bit_count()==1 for u,v in G):count['single-edge path']+=1
    j,Fj=low(expand(M))
    l,Q=high(Fj)
    j2,R=low(expand(X))
    assert j==j2
    groups=[u|v for u,v in G]
    maxima=[v.bit_length() for v in groups]
    lifted=set()
    for x in R:
        for tup in product(*(bits(groups[i])for i in bits(x))):
            lifted^={sum(1<<i for i in tup)}
    assert lifted==Fj
    assert Q=={sum(1<<(maxima[i]-1) for i in bits(x))for x in R if sum(maxima[i]for i in bits(x))==l}
    if j:count['positive j']+=1
    if len(Q)>1:count['ties']+=1
    if show:print('tied example:',len(M),j,l,[[i+1 for i in bits(x)]for x in Q])
    if z<=4:orders=permutations(range(z))
    else:orders=[rng.sample(range(z),z) for _ in range(4)]
    for pi in orders:
        count['orders']+=1
        # Sparse polynomial in state slots. Distinct monomials in one slot
        # represent distinct coefficients of the same ROABP state, not more states.
        T={(b,wt(E,fixed),0,0):{0} for b in branches}
        for i in pi:
            U=defaultdict(set)
            for (b,val,h,t),P in T.items():
                for bit in ([0,1]if i in cycles else [(b>>i)&1]):
                    price=val+wt(E,G[i][bit])
                    U[b,price,h,t]^=P
                    if bit:U[b,price,h+1,t+maxima[i]]^={x|1<<(maxima[i]-1)for x in P}
            T=U
        row=set()
        for (b,val,h,t),P in T.items():
            if (val,h,t)==(d,j,l):row^=P
        assert Q==row

def graph(E,n,only=None):
    count['graphs']+=1
    H=defaultdict(list)
    for M in pm(E,n):H[wt(E,M)].append(M)
    for d,M in H.items():
        if only is None or d==only:test_layer(E,n,d,M,only is not None)
    if not H:count['no pm']+=1
if __name__=='__main__':
    graph([],0)
    for x in product((None,0,1),repeat=6):
        graph([(a,b,w)for (a,b),w in zip(combinations(range(4),2),x) if w is not None],4)
    for n in [2,4,6,8,10]:
        for _ in range(100):
            E=[]
            for a,b in combinations(range(n),2):
                for k in range((rng.random()<.45)+(rng.random()<.11)):
                    E.append((a,b,rng.randint(-1,1)))
            rng.shuffle(E)
            graph(E,n)
    E=[(0,1,0)]*3+[(2,3,0),(4,5,0),(2,5,0),(3,4,0)]
    graph(E,6)
    a=(1,1,2,3,4,4,5)
    E=[(2*i,2*i+1,w) for wts in ((0,)*7,a) for i,w in enumerate(wts)]
    graph(E,14,6)
    print(count)

