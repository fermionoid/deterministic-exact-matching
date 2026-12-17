"""Four-chord counterexample. No mainline searches are used for the depth certificate."""
from itertools import combinations,chain
from collections import Counter,defaultdict
from ultra_check_127_audit import Graph,E
from ring_descent import Ring

def examples(t):
    s=4*t;b=2*t-1
    return 2*s,s,tuple((k,k+s) for k in (0,b,2*s,2*s+b))

def verify(t):
    D,s,C=examples(t);n=2*D
    g=Graph(D,s,C)
    assert len({E(a,g.h[a]) for a in chain.from_iterable(C)})==8
    if t>=3:
        pairs={a//2 for a in chain.from_iterable(C)}
        assert len(pairs)==8 and all((i+1)%D not in pairs for i in pairs)
    # A nonempty subset of chords forces a unique cycle completion if possible.
    targets=[]
    for k in range(1,5):
        for chords in combinations(C,k):
            z=sorted(chain.from_iterable(chords))
            A=set(chords)
            for l,h in zip(z,z[1:]+[z[0]+n]):
                if (h-l)%2==0:break
                A.update(E(i%n,(i+1)%n) for i in range(l+1,h,2))
            else:
                assert len(A)==D
                if sum(j!=(i^1) for i,j in A)==s:targets.append(frozenset(A))
    assert len(targets)==1 and set(C)<=targets[0]
    # Compute exact depth in ordered inverse forest, with all root choices.
    L=list(g.roots());depth={x:0 for x in L};par={x:None for x in L}
    bykey=defaultdict(list)
    for x in L:
        bykey[x[:2]].append(x)
        for z in g.rev(x,True):
            assert z not in depth and g.forward(z)==x
            L.append(z);depth[z]=depth[x]+1;par[z]=x
    good=[x for x in L if g.success(x)]
    assert len(good)==2*s
    def path(x):
        a=[]
        while x is not None:a.append(x);x=par[x]
        return a[::-1]
    for x in good:
        ancestor=path(x)[3]
        assert g.count(ancestor[2])==1
        assert sorted(depth[p] for p in bykey[ancestor[:2]])==[1,3]
    R=Ring(D,s,C)
    assert set(X[1:] for X in R.reverse_tree())==set(bykey)
    assert R.search()[0]==targets[0]
    assert R.search(True)[0] is None
    assert all(g.search(mode) is None for mode in range(4))
    seen,_,hits=g.search(full=True)
    assert not hits and all(g.count(P)<2 for i,j,P in seen.values())
    for i in range(1,s,2):
        j=3*s-4-i
        for x,y,h in [(i,j,(s+1-i)//2),(j,i,(i+1)//2)]:
            X,=[X for X in bykey[x,y] if X[2][0]==s and g.count(X[2])==1]
            assert depth[X]==h
            if x==j or h<=2:assert all(g.count(z[2])==1 for z in g.rev(X,True))
    if t==2:
        assert len(L)==112 and len(seen)==56 and len(bykey)==104
        assert set(g.states())==set(L)
        assert len(list(g.matchings(0,s)))==1
        print("central target",sorted(targets[0]))
        print("predecessor layers",sorted(Counter(depth[x] for x in good).items()))
        for k,a in sorted(bykey.items()):
            if sorted(depth[x] for x in a)==[1,3]:
                print("collision",k,[(depth[x],[(i,j) for i,j in C if x[2][i]==j]) for x in a])
        print("shortest successes", [[x[:2] for x in path(p)] for p in good if depth[p]==6])
        print("main full used",R.search()[1],"merged",R.search(True))
    return len(L),len(seen),len(good)
if __name__=="__main__":
    for t in range(2,17):
        print("t",t,"ordered, merged, success",verify(t))

