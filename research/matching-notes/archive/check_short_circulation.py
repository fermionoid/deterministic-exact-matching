from collections import Counter
from fractions import Fraction as F
from itertools import permutations
from random import Random
from short_circulation import close_bridges, balanced
from local_interval import Move


def check_merge(rng):
    stats=Counter()
    for n in range(1,7):
        for d in (F(1), F(2,3), F(3,5), F(1,2), F(2,5)):
            for L in (1,2,3):
                mass=[rng.randint(1,4) for i in range(n)]
                W=sum(mass)
                pi=[F(z,W) for z in mass]
                # Convex mixture of resampling and a nonreversible
                # diagonal-plus-Hamiltonian circulation.
                lam=F(1) if d==1 else F(3,4)
                arcs=[]
                flow=[]
                for i in range(n):
                    for j in range(n):
                        z=lam*pi[i]*pi[j]
                        if (i+1)%n==j:z+=(1-lam)/W
                        if i==j:z+=(1-lam)*(mass[i]-1)/W
                        b=rng.randrange(1,5)
                        parts=[z] if b<4 else [z/3, 2*z/3]
                        for frac in parts:
                            arcs.append((i,j,(-1)**(i+j)))
                            flow.append(frac)
                weights=close_bridges(n,arcs,flow,L,d)
                found=[F(0)]*len(arcs)
                for c,z in weights.items():
                    for e in c.edges:
                        found[e]+=z
                    assert len(set(c.sites))==len(c.sites)
                assert found==flow
                stats['cases']+=1
                stats['cycles']+=len(weights)
    # P has genuine zeros. The n=12 case gives s=8<n.
    for n in (4,6,9,12):
        arcs=[(i,j,0) for i in range(n) for j in range(n) if i!=j]
        weights=close_bridges(n,arcs,[F(1,n-1)]*len(arcs),2)
        assert max(map(lambda c:len(c.sites),weights))<=8
        stats['cases']+=1
        stats['cycles']+=len(weights)
    return stats


def check_packs(rng):
    stats=Counter()
    def verify(moves,coeff,s,h=None,B=1,require=True):
        idx=balanced(moves,coeff,s,h,B)
        stats['runs']+=1
        if idx is None:
            assert not require
            return
        assert idx and len(idx)<=2*s
        use=[v for i in idx for v in moves[i].sites]
        assert len(set(use))==len(use)
        assert sum(moves[i].gain for i in idx)==0
        if h is not None:assert sum(h[i] for i in idx)<=0
        stats['packs']+=1
    for s in range(1,16):
        for p in range(1,s+1):
            for q in range(1,s+1):
                rows=[(p,p)]*q+[(-q,-q)]*p
                rows*=5*s
                rng.shuffle(rows)
                moves = [Move(tuple(range(i*s,(i+1)*s)),(),a) for i,(a,b) in enumerate(rows)]
                verify(moves,[1]*len(moves),s)
                verify(moves,[1]*len(moves),s,[b for a,b in rows],1,False)
    # A few families above the sufficient threshold of the secondary proof.
    for s in (1,2,3,4):
        blocks=(24*s**6)//(2*s*s)+1
        # 2s cycles per block at coefficient one. Increase blocks if needed.
        qty=2*s*blocks
        moves=[Move(tuple(range(i*s,(i+1)*s)),(),s*(-1)**i) for i in range(qty)]
        assert qty*s>24*s**6
        verify(moves,[1]*qty,s,[c.gain for c in moves])
    for s in (1,2,3,5,6):
        for _ in range(32):
            m=8*s**3+4
            # Each location is in a positive and a negative cycle.
            A=[i for i in range(s*m)]
            B=A[:]; rng.shuffle(B)
            moves=[];h=[]
            for j in range(m):
                c=rng.randint(1,s)
                h0=rng.randint(-s,s)
                for row,sig in ((A,1),(B,-1)):
                    moves.append(Move(tuple(row[j*s:(j+1)*s]),(),sig*c))
                    h.append(sig*h0)
            lam=[F(1,2)]*len(moves)
            verify(moves,lam,s)
            verify(moves,lam,s,h,1,False)
    return stats


if __name__=='__main__':
    random=Random(122)
    print('rational decompositions',dict(check_merge(random)),flush=True)
    print('balanced packs',dict(check_packs(random)))
