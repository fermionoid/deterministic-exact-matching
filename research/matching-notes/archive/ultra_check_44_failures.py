"""Counterexamples to weakened versions. All edge identifiers start at zero."""
from itertools import combinations
from ultra_check_44_table import Instance,mask,bits,lattice,inside,expand,splice,petersen
from ultra_check_44_paths import blocks,families,unadapted

def generates(I,S,U):
    rows=lattice(I.V[p] for p in S)
    return all(inside(rows,I.V[q]) for q in U)
def deletion():
    # Smaller witness if the erroneous deletion rule is also used at ten vertices.
    J=Instance(petersen()+[(0,2)])
    assert J.ok and len(J.P)==8 and not J.Q[frozenset(J.P)]
    old={p for p in J.P if not p>>15&1}
    new=set(J.P)-old
    assert new=={mask([3,7,8,11,15]),mask([5,11,13,14,15])}
    assert all((p&mask(range(5,10))).bit_count()%2==int(p==mask([5,11,13,14,15])) for p in J.P)
    assert all(not generates(J,old|{p},J.P) for p in new)
    print('10 outside the recursion',len(old),'remaining, both individual extensions fail')
    E=expand(petersen(),0)[:-3]+[(0,11),(10,11),(0,5),(10,5)]
    I=Instance(E)
    assert I.ok and len(I.P)==10 and not I.Q[frozenset(I.P)]
    A=mask([0,2,4,6,7,10])
    C=mask([0,4,9,10,12,13])
    for i in [1,10]:
        J=Instance(E[:i]+E[i+1:])
        assert J.ok
        F={p for p in I.P if not p>>i&1}
        assert len(lattice(I.V[p] for p in F))==7 and len(lattice(I.V.values()))==8
        for L in families(J.Q[frozenset(J.P)]):
            W=list(blocks(J,L))
            assert sum(K.nonbip for K in W)==1
            assert sum(K.pet for K in W)==int(i==10)
        Y=set(I.P)-F
        if i==10:
            assert Y=={A,C}
            assert all((p&mask(range(5,10))).bit_count()%2==int(p==C) for p in I.P)
            assert all(not generates(I,F|{p},I.P) for p in Y)
        else:
            assert all(generates(I,F|{p},I.P) for p in Y)
        print('delete edge',i,'remaining',len(F),'all extensions successful',i!=10)
def two_bricks():
    I=Instance(splice(petersen(),0,petersen(),0))
    cross=mask([24,25,26])
    F=frozenset(M for M in I.P if (M&cross).bit_count()==1)
    R=set(I.P)-F
    assert len(F)==12 and len(R)==4 and I.cover[F]==[frozenset(I.P)]
    assert I.jump[F,frozenset(I.P)]==1
    for L in families(I.Q[F]):
        assert sum(K.pet for K in blocks(I,L))==2
    def parity(M):return tuple((M&mask(range(i,i+5))).bit_count()%2 for i in (3,15))
    assert set(map(parity,F))=={(0,0)}
    assert len(set(map(parity,R)))==4
    print('18 triple choices',[(tuple(bits(M)), parity(M)) for M in sorted(R)])
    counts=[sum(generates(I,F|set(SS),I.P) for SS in combinations(R,k)) for k in range(1,5)]
    print('18 success counts by number selected',counts)
    assert counts==[0,0,4,1]
def adaptation():
    I=Instance(unadapted())
    V=(1<<14)-1
    T=V^mask([0,11,12])
    U=mask([1,10,13])
    D=mask([2,3,4,5,6,7,8,9,10])
    E=mask([1,10,11,12,13])
    H=I.tight[T]&I.tight[U]
    P=frozenset(I.P)
    assert I.cover[H]==[P] and I.Q[H]=={T,U,D,E} and I.Q[P]=={D,E}
    bad=frozenset((T,U))
    assert bad in families(I.Q[H]) and not any(L<=bad for L in families(I.Q[P]))
    K=next(K for K in blocks(I,bad) if K.pet)
    assert len(K.inc.keys()-I.Q[P])==2
    for L in families(I.Q[H]):
        if L==bad:continue
        assert any(Z<=L for Z in families(I.Q[P]))
        assert all(not (K.inc.keys()-I.Q[P]) for K in blocks(I,L) if K.pet)
    S=mask([2,3,6,8,10])
    W=S|mask([1,13]);Z=W|mask([11,12])
    F=H&I.tight[S]
    M=mask([2,7,8,11,20,21,22])
    assert len(F)==7 and len(H)==10 and len(P)==16 and M in P
    assert all(M not in J for J in I.above[F] if J!=P)
    assert I.jump[F,H]==2 and I.Q[F]-I.Q[H]=={S,W,Z}
    assert [I.s(M,s) for s in (S,W,Z)]==[2,3,2]
    assert len(I.cover[F])==2
    other=next(G for G in I.cover[F] if G!=H)
    assert I.Q[F]-I.Q[other]=={T,U,W}
    L=frozenset((D,T))
    assert L in families(I.Q[H])
    K=next(K for K in blocks(I,L) if K.pet)
    assert {I.sh[s] for s in (S,W,Z)}&K.cuts=={I.sh[S]}
    print('14 edges',I.E)
    print('14 unadapted split passes through Petersen; lifted and other slacks', [I.s(M,s) for s in (S,W,Z)])
if __name__=='__main__':
    deletion()
    two_bricks()
    adaptation()
