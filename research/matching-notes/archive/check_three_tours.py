"""Check construction and both maps without calling an exact matching oracle."""
from collections import Counter
from random import Random
from itertools import chain,product
from three_tours import build,adj,links,three_check
from check_double_word import full_matchings,sample_inputs

def check(t,deep=False):
    N=t.base.n//2
    n=t.n
    m=t.base.n*(2*t.base.q+1)
    assert (n-t.bound)%(2*t.L)==0 and t.target<=t.covered
    assert all(v<t.bound for x in t.D[:m] for v in x)
    assert all(v>=t.bound or w>=t.bound for v,w in t.D[m:])
    # Direct check of the distance from a cut site to the next cut.
    # From the guard-side endpoint, the walk must start red, then blue.
    if not deep:return
    a,b,c=(adj(n,Z) for Z in (t.D,t.G,t.F))
    cut={v for u,w in t.D if min(u,w)<t.bound<=max(u,w)
         or (min(u,w)>=t.bound and (u-t.bound)//(2*t.L)!=(w-t.bound)//(2*t.L))
         or (u>=t.bound and w>=t.bound and (u-w)%2==0)
         for v in (u,w)}
    # Normal guard D edges include a wrap. The cut pair in the same
    # guard cannot itself be restored because D+G is one tour.
    for s in range(t.bound,n,2*t.L):
        x=s+2*(2*t.covered+2)
        for v in (x,x+3):
            assert v in cut
            cur={v}
            for _ in range(t.covered):
                red={w for u in cur for w in (b[u],c[u])}
                assert not red & cut and all(s<=w<s+2*t.L for w in red)
                cur={a[w] for w in red}
                assert all(s<=w<s+2*t.L for w in cur)

def enumerate_core(t):
    # Suppress the guaranteed new blue edges and enumerate old matchings.
    n=t.bound-2*(t.base.n//2)
    B=[(*e,0) for e in t.D if max(e)<n]
    R=[(*e,1) for M in (t.G,t.F) for e in M if max(e)<n]
    for S in full_matchings(n,B+R):
        u=frozenset(range(len(B)))-set(S)
        if len(u)==t.target:yield u

def tests():
    # A mixture of loops, parallel edges, bipartite and nonbipartite cases.
    for h in range(1,4):
        for b in product(range(2),repeat=h):
            yield 2,[(0,1,i) for i in b],sum(b)%2
    for E in [[(0,1,0),(1,2,1),(2,0,1),(2,3,1)],
              [(0,1,0),(2,1,0),(0,3,1),(3,2,0)],
              [(0,1,1),(0,2,0),(0,3,0)],[(0,1,1),(0,2,0),(3,4,1),(3,5,0)]]:
        for r in range(3):yield 1+max(max(a,b) for a,b,c in E),E,r
    for i,(n,E) in enumerate(sample_inputs()):
        if n<=4 and i%7==0:yield n,E,(i//7)%(n//2+1)
        if n>=5 and i%13==0:yield n,E,(i//13)%(n//2+1)
    for n,E,r in [(0,[],0),(0,[],2),(1,[],0),(2,[(0,0,0)],0),
                  (2,[(1,0,1)],-1),(4,[(0,1,1),(1,0,0),(2,3,1)],2)]:yield n,E,r

def main():
    st=Counter()
    for i,(n,E,r) in enumerate(tests()):
        t=build(n,E,r)
        check(t,i in (0,18,27))
        st['tested']+=1
        st['bipartite' if t.side else 'nonbipartite']+=1
        st['maximum_order']=max(t.n,st['maximum_order'])
        sols=[M for M in full_matchings(n,E) if sum(E[j][2] for j in M)==r]
        want=set()
        for M in sols:
            U=t.lift(M)
            assert U not in want and t.project(U)==M
            want.add(U)
            red=t.red_edges(U)
            assert len(red&set(t.F))==t.base.n//2
            assert len(red&set(t.G))==t.target-t.base.n//2
            st['matched']+=1
        if t.base.n<=6:
            assert want==set(enumerate_core(t))
            st['core_tests']+=1
        if i%20==19:print(i+1,st,flush=True)
    print(st)
if __name__=='__main__':main()
