"""Oracle for physical column classes and bounded short-cycle search."""
from itertools import product,combinations
from random import Random
from collections import Counter
import odd_joins as o

counts=Counter()
def check(n,E,keep,units,bounds):
    partial=[(0,0)]
    for j,(a,b) in enumerate(E):
        if keep>>j&1:
            partial += [(x|(1<<j),v^(1<<a)^(1<<b)) for x,v in partial]
    C=[x for x,v in partial if not v]
    if any(x and not x&units for x in C):return
    # Truth: simple cycles are inclusion-minimal nonzero even sets.
    minimal=[]
    for x in sorted(C[1:],key=int.bit_count):
        if all(y&x!=y for y in minimal):
            minimal.append(x)
    col=[tuple(i for i,x in enumerate(C) if x>>j&1) for j in range(len(E))]
    toll={x:len({a for j,a in enumerate(col) if x>>j&1}) for x in minimal}
    for L in bounds:
        possible=[x for x in minimal if toll[x]<=L and (units&x).bit_count()<=24*L]
        got=o.short_cycle(n,E,keep,units,L)
        assert (not possible and not got) or got in possible,(n,E,keep,units,L,got,possible)
        counts['calls']+=1
        if got:
            left=sum(not (x&got) for x in C)
            drop=len(C).bit_length()-left.bit_length()
            assert 1<=drop<=toll[got]
            counts['cycles']+=1
            if toll[got]<got.bit_count():counts['saved']+=1
            if toll[got]>drop:counts['strict']+=1

def main():
    E=[(0,0),(0,1),(0,1),(1,2),(0,2),(2,3),(1,3),(3,3)]
    for states in product((0,1,2),repeat=len(E)):
        keep=sum((k>0)<<j for j,k in enumerate(states))
        J=sum((k==2)<<j for j,k in enumerate(states))
        check(4,E,keep,J,(1,2,3,4))
    rnd=Random(149)
    for _ in range(600):
        n=rnd.randrange(1,9)
        E=[(rnd.randrange(n),rnd.randrange(n)) for _ in range(rnd.randrange(13))]
        keep=rnd.getrandbits(len(E))|rnd.getrandbits(len(E))
        J=keep & (rnd.getrandbits(len(E))|rnd.getrandbits(len(E)))
        check(n,E,keep,J,(1,2,3,6))
    # Equal forms belonging to two distinct segments in a cubic graph.
    E=[(0,4),(1,5)]+list(combinations(range(4),2))[1:]+list(combinations(range(4,8),2))[1:]
    M=(1<<len(E))-1
    check(8,E,M,M,[5])
    x=o.short_cycle(8,E,M,M,5)
    assert (x&3)==3 and x.bit_count()==6
    # Mark budget counts physical J edges, not equivalence classes.
    for n in (23,24,25,48,49):
        E=[(j,(j+1)%n) for j in range(n)]
        M=(1<<n)-1
        for limit in (1,2):
            assert o.short_cycle(n,E,M,M,limit)==(M if n<=24*limit else 0)
    print(counts, 'mark threshold checks',10)
if __name__=='__main__':
    main()
