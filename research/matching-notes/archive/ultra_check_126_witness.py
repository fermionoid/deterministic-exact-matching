"""Independent checks of the compressed-search counterexamples.
The full graph is built by pairwise incidence with facets, the narrow
graph by deleting an allowed point of the old odd interval.
"""
from collections import defaultdict,Counter
from itertools import combinations
from ultra_check_126_walk import graph,kernel,bfs

def build(n,t):
    B=tuple(t*j%n for j in range(n))
    K,F,A=graph(B,3)
    assert all(all(X in F or R in A[X] for X in A[R]) for R in A)
    return K,F,A
def path(start,G):
    K,F,A=G
    Q=[start];par={start:None}
    for x in Q:
        if x in F:
            L=[]
            while x is not None:L.append(x);x=par[x]
            return L[::-1]
        for y in A[x]:
            if y not in par:par[y]=x;Q.append(y)
    raise ValueError
def orbit(R,t,h,n=15):
    return tuple(sorted((v*t+h)%n for v in R))
def gaps(R,t,n):
    L=orbit(R,t,0,n)
    return sorted(b-a for a,b in zip(L,L[1:]+(L[0]+n,)))
def check_start(R):
    edges=[]
    for t in (1,4):
        cycle=[(j*t)%15 for j in range(15)]
        j=cycle.index(3)
        L=cycle[j+1:]+cycle[:j]
        edges.append(set(frozenset(p) for p in zip(L[::2],L[1::2])))
    Q=[0,4,5,1,2]
    assert tuple(sorted(Q))==R
    assert all(frozenset(p) in edges[1-j%2] for j,p in enumerate(zip(Q,Q[1:])))
def facet_check(n,t,G):
    K,F,A=G
    owners=defaultdict(list)
    for side,s in enumerate((1,t)):
        # Enumerate all triples of edges on this original cycle.
        E=[{v,(v+s)%n} for v in range(n)]
        for M in combinations(E,3):
            S=set.union(*M)
            if len(S)!=6:continue
            for z in S:owners[tuple(sorted(S-{z})),side].append(z)
    assert set(K)=={R for R,s in owners if (R,1-s) in owners}
    for R in K:
        assert K[R]==tuple(tuple(sorted(owners[R,s])) for s in range(2))
    U=defaultdict(set)
    for R in K:
        for S in K[R]:
            for z in S:
                vec=set(R)|{z}
                for y in R:
                    T=tuple(sorted(vec-{y}))
                    if T in K:U[R].add(T)
    assert all(set(A[R])<=U[R] for R in K)
    root=min(K)
    L=[root];seen={root}
    for x in L:
        for y in U[x]-seen:seen.add(y);L.append(y)
    assert seen==set(K)
    # Every wide target from a nonsuccess vertex is narrow-adjacent or
    # attainable via an intermediate vertex, unless we already reached success.
    for x in set(K)-F:
        for y in U[x]-set(A[x]):
            assert any(z in F or y in A[z] for z in A[x])
    print(n,'ridges',len(K),'success',len(F),'keys',len(set(K.values())),
          'wide edges',sum(map(len,U.values()))//2)
def exclude_single_source_layer_failure(G,n):
    # If a layer-respecting traversal could miss every success, each
    # retained ridge would belong to the greatest closed set U. For
    # these two graphs every new key has at most one viable choice
    # until a new key with zero viable choices forces a contradiction.
    K,F,A=G
    U=kernel(*G)
    failed=Counter()
    for R in U:
        frontier={R}
        seen={K[R]}
        level=0
        while frontier:
            level+=1
            options=defaultdict(set)
            for x in frontier:
                for y in A[x]:
                    if K[y] in seen:continue
                    bucket=options[K[y]]
                    if y in U:bucket.add(y)
            assert options
            if not all(options.values()):
                failed[level]+=1
                break
            assert all(len(b)==1 for b in options.values())
            frontier=set.union(*options.values())
            seen.update(options)
    print(n,"kernel",len(U),"forced rejection by layer",sorted(failed.items()))
    assert sum(failed.values())==len(U)
    assert failed==({1:105,2:30} if n==15 else {1:189,2:216,3:162})

def small():
    G=build(15,4);K,F,A=G
    facet_check(15,4,G)
    exclude_single_source_layer_failure(G,15)
    bases=[(0,1,2,4,5),(0,1,2,12,13),(0,1,3,4,7),(0,1,3,4,12),
           (0,1,3,11,12),(0,1,4,5,8),(0,1,4,5,12)]
    s=bases[0]
    check_start(s)
    P=path(s,G)
    print("success path",[(R,K[R]) for R in P])
    assert P==[s,(0,1,4,5,14),(0,4,5,10,14)]
    rep={K[orbit(R,1,h)]:(j+1,h) for j,R in enumerate(bases) for h in range(15)}
    assert len(rep)==105
    assert all(not (set(a)&set(b)) for a,b in rep)
    for j,R in enumerate(bases):
        print(j+1,R,K[R],"narrow destination keys",[rep[K[u]] for u in A[R]])
        for h in range(15):assert all(K[v] in rep for v in A[orbit(R,1,h)])
    assert K[P[1]]==K[orbit(bases[1],1,14)]
    assert not F.intersection(A[orbit(bases[1],1,14)])
    # First encounter at recursive descent, without changing representatives.
    def pr(R):return (-sum(gaps(R,t,15)[-1] for t in (1,4)),R)
    def dfs(s):
        seen={}
        def run(x):
            if K[x] in seen:return
            seen[K[x]]=x
            for y in sorted(A[x],key=pr):run(y)
        run(s)
        return seen
    seen=dfs(s)
    assert set(seen)==set(rep) and not F.intersection(seen.values())
    print('DFS',len(seen),'successes',len(F.intersection(seen.values())),
          'kept in place of path[1]',seen[K[P[1]]])
    misses=sum(not F.intersection(dfs(x).values()) for x in K)
    print("DFS failed start count",misses)
    assert misses==120
    # FIFO, starting from the symmetric orbit of an initial construction.
    L=[orbit(s,t,h) for t in (1,4,11,14) for h in range(15)]
    seen={K[x]:x for x in L}
    assert len(seen)==len(L)==60
    for x in L:
        for y in A[x]:
            if K[y] not in seen:seen[K[y]]=y;L.append(y)
    assert set(seen)==set(rep) and not F.intersection(seen.values())
    print("multi-start FIFO",len(seen),'successes',len(F.intersection(seen.values())))
    print("single-start FIFO failures by order", [sum(not bfs(x,G,i)[0] for x in K) for i in range(4)])
def eager():
    G=build(27,10);K,F,A=G
    facet_check(27,10,G)
    exclude_single_source_layer_failure(G,27)
    s=(0,1,6,16,17)
    print("success path",[(R,K[R]) for R in path(s,G)])
    def delay(y):
        for t in (1,19): # inverse of 10 modulo 27 is 19
            w=gaps(y,t,27)
            if w.count(1)==3 and w[-1] in (16,17):return True
        return False
    assert 10*19%27==1
    Q=[s];seen={K[s]:s}
    fallback=0
    while Q:
        for i,x in enumerate(Q):
            if all(K[y] in seen or not delay(y) for y in A[x]):break
        else:
            i=0;fallback+=1
        x=Q.pop(i)
        for y in A[x]:
            assert y not in F
            if K[y] not in seen:seen[K[y]]=y;Q.append(y)
    print('single-start whole batch',len(seen),'successes',len(F.intersection(seen.values())),'fallback',fallback)
    assert len(seen)==189 and fallback==0
if __name__=='__main__':
    small()
    eager()

