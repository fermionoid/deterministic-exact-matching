"""Independent full enumeration versus the frozen Ring methods."""
from ultra_check_127_audit import Graph,side,E,short
from ring_descent import Ring
from itertools import product, combinations
from collections import defaultdict,Counter
from functools import lru_cache
from random import Random

def as_edges(P):return frozenset((i,j) for i,j in enumerate(P) if i<j)
def conv(X):
    u,v,P=X
    return as_edges(P),u,v

def projection(g,states):
    d=g.d
    # Perfect matchability from the physical one-side graph, no descent.
    @lru_cache(None)
    def perfect(A):
        if not A:return True
        i=min(A)
        return any(perfect(A-{i,j}) for j in g.red[i]&A)
    can={}
    for z in (0,1):
        for R in combinations(range(d),g.r):
            verts=frozenset(2*i+(z^(i%2)) for i in R)
            if perfect(verts):
                for v in R:
                    key=(z,frozenset(R)-{v})
                    can.setdefault(key,set()).add(v)
    both={T for z,T in can if (1-z,T) in can}
    def rho(P):return frozenset(i for i in range(d) if P[2*i]!=2*i+1)
    groups=defaultdict(set);succ=set()
    for X in states:
        u,v,P=X;R=rho(P);Y=g.forward(X);T=rho(Y[2])
        groups[R].add(P)
        if g.success(X):succ.add(R)
        if T!=R:
            assert len(T-R)==len(R-T)==1
            assert can[side(u),R]>=(T-R)
    assert set(groups)==both
    assert succ=={T for T in both if can[0,T]&can[1,T]}
    ends=[a for e in g.chords for a in e]
    if len({E(a,g.h[a]) for a in ends})==len(ends):
        assert all(len(V)<=4 for V in groups.values())
    return len(both),len(succ)
def compare(g,alltargets=False):
    R=Ring(g.d,g.r,g.chords)
    states=set(g.states());L=list(R.reverse_tree())
    assert len(L)==len(states) and set(L)=={conv(t) for t in states}
    roots=set(g.roots())
    assert {R.anchor(i) for i in range(g.d)}=={conv(t) for t in roots if t[0]%2==0}
    targets={as_edges(p) for p in g.matchings(0,g.r)}
    pre=defaultdict(set)
    for X in states:pre[conv(g.forward(X))].add(conv(X))
    for Y in states:
        X=conv(Y)
        M,u,v=X
        assert set(R.state(M))=={u,v}
        ans=R.success(X)
        assert bool(ans)==g.success(Y)
        if ans:assert ans in targets
        Z=R.forward(X)
        assert Z==conv(g.forward(Y))
        assert len(M-Z[0])<=2 and len(Z[0]-M)<=2
        assert not ((Z[0]-M)&R.chords)
        preds=list(R.predecessors(X))
        assert len(preds)==len(set(preds)) and set(preds)==pre[X]
        for i in (range(g.d) if alltargets else [u%g.d]):
            path=list(R.descent(X,i))
            assert path[0]==X and path[-1][0]==R.anchor(i)[0]
            assert len(path)<=g.d*(len(M&R.chords)+1)
            assert all(a in pre[b] for a,b in zip(path,path[1:]))
    answer,num=R.search()
    assert (answer in targets if targets else answer is None)
    hit,n=R.search(True)
    if hit:assert hit in targets
    br,sr=projection(g,states)
    return len(states),len(targets),br,sr
def run():
    rng=Random(127);stats=Counter()
    for d in range(2,13,2):
        C=[(i,j) for i,j in combinations(range(2*d),2) if side(i)==side(j) and j-i not in (1,2*d-1)]
        samples=[[],C] if d<=6 else [[]]
        if d==4:samples=[[a for a,b in zip(C,I) if b] for I in product((0,1),repeat=len(C))]
        else:
            samples.extend(short(d,rng) for _ in range(12))
            samples.extend(rng.sample(C,min(len(C),d//2+2)) for _ in range(8))
        for ch in samples:
            for r in range(2,d+1,2):
                m,k,b,s=compare(Graph(d,r,ch),alltargets=(d<=6))
                stats.update(tests=1,states=m,targets=k,ridges=b,successful_ridges=s)
        print(d,dict(stats),flush=True)
    print("counterexample",compare(Graph(16,8,[(0,8),(3,11),(16,24),(19,27)]),True))
if __name__=="__main__":run()

