"""Independent enumeration on the original graph, the literal word and each local gap."""
from collections import Counter,defaultdict
from itertools import combinations, permutations, product
from random import Random
import double_word as dw

def fail(fn,*args):
    try:fn(*args)
    except (ValueError,TypeError):return
    raise AssertionError('accepted invalid input')
def original(n,edges,r):
    if n==0:return {()} if r==0 else set()
    if n>2*len(edges) or n&1 or not 0<=r<=n//2:return set()
    return {ids for ids in combinations(range(len(edges)),n//2)
            if sum(edges[i][2] for i in ids)==r
            and len(set(x for i in ids for x in edges[i][:2]))==n}
def parts(n,edges):
    if n>15:return True
    return any(all(((s>>u)^(s>>v))&1 for u,v,c in edges if u!=v) for s in range(1<<n))
def positions(word,D):
    seq=[k for k,v in enumerate(word) if v not in D]
    return all((x-i)%2==0 for i,x in enumerate(seq))
def core_pm(w,h):
    # Reconstruct blue edges and red forest from the flattened string, not from ports.
    occur=defaultdict(list)
    for i,v in enumerate(w):
        if v<h:occur[v].append(i)
    assert set(occur)==set(range(h)) and all(len(a)==2 for a in occur.values())
    mate={x:y for a in occur.values() for x,y in [a,a[::-1]]}
    def pm(U,D):
        if not U:yield D;return
        x=min(U,key=lambda x:(mate[x] in U)+(x-1 in U)+(x+1 in U))
        if mate[x] in U:yield from pm(U-{x,mate[x]},D)
        for y in (x-1,x+1):
            if y in U:yield from pm(U-{x,y},D|{w[x],w[y]})
    yield from pm(set(mate),frozenset())

def case(n,E,r):
    target=original(n,E,r)
    w=dw.build_word(n,iter(E),r)
    h=w.core.instance.h-1
    assert w.gap==2*w.d+3 and Counter(w.word)==Counter({i:2 for i in range(w.size)})
    assert all(x!=y for x,y in zip(w.word,w.word[1:]))
    j=0
    for k in range(h,w.size,w.gap):
        while w.word[j]<h:j+=1
        assert j>0 and w.word[j-1]<h
        for i in range(w.gap):
            assert w.word[j+2*i]==w.word[j+2*((i+1)%w.gap)+1]==k+i
        j+=2*w.gap;assert w.word[j]<h
    assert all(x<h for x in w.word[j:])
    bip=len(set(w.word[::2]))==w.size
    if parts(n,E):assert bip
    if bip:
        P,t=w.permutation()
        assert sorted(P)==list(range(w.size)) and all(j not in (i,i-1) for i,j in enumerate(P))
    else:fail(w.permutation)
    T={}
    for ids in target:
        D=w.lift(reversed(ids))
        assert len(D)==w.d and positions(w.word,D)
        assert D not in T and w.project(iter(D))==ids;T[D]=ids
        if bip:
            kept=[k for k,v in enumerate(w.word[::2]) if v not in D]
            assert len(kept)==t and w.project_positions(kept)==ids
            fail(w.project_positions,kept+kept[:1])
    C=[D for D in core_pm(w.word,h) if len(D)==w.d]
    assert len(C)==len(target) and set(C)==set(T)
    fail(w.lift,[len(E)]);fail(w.project,[0,0])
    fail(w.project,range(w.d-1))
    return len(C),bip
def brute_gap(L):
    # Min number of omitted blue pairs given left/right connectors; tiny path graphs only.
    best={}
    W={2*j:2*((j+1)%L)+1 for j in range(L)}
    W.update({y:x for x,y in W.items()})
    def enum(U,used):
        if not U:
            yield L-used;return
        x=min(U)
        if W[x] in U:yield from enum(U-{x,W[x]},used+1)
        if x+1 in U:yield from enum(U-{x,x+1},used)
    for l,r in product([0,1],repeat=2):
        best[l,r]=min((z for z in enum(set(range(l,2*L-r)),0) if z),default=None)
    assert best[1,0]==best[0,1]==None
    assert best[1,1]==best[0,0]==(L+1)//2
    return best
def det(M):
    n=len(M);Z=[row[:] for row in M];d=1
    for i in range(n):
        if not Z[i][i]:
            p=next((j for j in range(i+1,n) if Z[j][i]),None)
            if p==None:return 0
            Z[i],Z[p]=Z[p],Z[i];d=-d
        u=Z[i][i];assert abs(u)==1;d*=u
        for r in range(i+1,n):
            f=Z[r][i]//u
            if f:
                for j in range(i,n):Z[r][j]-=f*Z[i][j]
    return d
def minors():
    checked=0
    for n in range(7):
        for P in permutations(range(n)):
            for M in range(1<<n):
                X=[i for i in range(n) if M>>i&1]
                T=[i for i in range(n) if not (M>>i&1)]
                A=det([[int(i<=P[j]) for j in X]for i in X])
                B=det([[int(P[i]==j)-int(P[i]+1==j) for j in T]for i in T])
                s=(-1)**sum(P[i]>P[j] for i,j in combinations(X,2))
                assert A==s*dw.interleaves(P,X) and bool(A)==bool(B)
                checked+=1
    print('minor tests',checked)
def run():
    print('gap minima',[(L,brute_gap(L)[1,1])for L in range(3,26,2)])
    minors()
    cases=[(0,[],0),(0,[],1),(10**100,[],0),(2,[(1,1,1)],0),
           (4,[(0,1,0),(0,2,1),(0,3,1)],1),(2,[(0,0,1),(1,0,1),(1,1,0),(0,1,1)],1),
           (6,[(0,1,1),(1,2,0),(2,0,1),(3,4,0),(4,5,1),(3,5,0)],2)]
    rand=Random(156)
    for n,cnt in [(2,24),(4,100),(6,16)]:
        for _ in range(cnt):
            E=[(i,i+1,rand.randrange(2))for i in range(0,n,2)]
            E.extend((rand.randrange(n),rand.randrange(n),rand.randrange(2)) for j in range(rand.randrange(1,7)))
            rand.shuffle(E);cases.append((n,E,rand.randrange(n//2+1)))
    print('cases',len(cases),Counter(case(*args) for args in cases))
if __name__=='__main__':run()
