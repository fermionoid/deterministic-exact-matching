"""Ultra 248. Construct the physical instance with a single common
denominator. Check the mixing of the renewal matrix and a rigorous error
bound; also power the small lumped chain on a separate implementation.
No dependency on mainline code.
"""
from collections import Counter
from fractions import Fraction as F


def renewal(T, L):
    # u[j] = probability to be at some terminal j steps after any terminal.
    u = [F(1)]
    for j in range(1, L + 1):
        u.append(sum(u[max(0, j-T):j], F(0))/T)
    assert all(F(1,T) <= v <= F(3,T) for v in u[1:])
    for steps in (2*T, L):
        # starting distance a to the first terminal, final depth b (1-based)
        ratio = [u[steps-a-b]*F(T+1, 2)
                 for a in range(T) for b in range(1, T+1)]
        if steps == 2*T:
            assert min(ratio) >= F(1, 2) and max(ratio) <= 2
        else:
            assert min(ratio) >= F(15,16) and max(ratio) <= F(17,16)
    return min(ratio), max(ratio)


def direct_lumped(T,L):
    # L-step law of the unperturbed matrix from each possible distance to
    # the nearest terminal. Aggregate identical copies of each chain.
    chains = [(j,k) for j in range(1,T+1) for k in range(j)]
    for a in range(T):
        counts = { (a+1, 0): 1 }
        for step in range(L):
            new = Counter()
            for (j,k),x in counts.items():
                if k+1 < j:
                    new[j,k+1] += T*x
                else:
                    for h in range(1,T+1):
                        new[h,0] += x
            counts = new
        assert sum(counts.values()) == T**L
        for point in chains:
            ratio = F(counts[point]*len(chains), T**L)
            assert F(15,16) <= ratio <= F(17,16)


def verify(T, power=False):
    assert T >= 16 and T%4 == 0
    L = 10*T
    m = T*T
    n = m*(T+1)//2
    r = n//2
    blocks = []
    start = 0
    for length in range(1,T+1):
        for _ in range(T):
            blocks.append(list(range(start,start+length)))
            start += length
    assert start == n and n%2 == 0
    U = {b[-1] for b in blocks}
    internal = [v for b in blocks for v in b[:-1]]
    assert len(U) == m and len(internal) == n-m
    groups = [(b[i],b[i+1],b[i+2],b[i+3]) for b in blocks
              for i in range(0, len(b)-4, 4)]
    M = len(groups)
    assert M == T*T*(T-4)//8
    assert len(set(v for h in groups for v in h)) == 4*M
    special = tuple(blocks[T])  # a length-two path, first -> terminal
    ring = dict(zip(internal, internal[1:]+internal[:1]))
    ring.update({u:u for u in U})
    stitch = (internal[-1],internal[0])
    swap = {v:v for v in range(n)}
    for a,b,c,d in groups:
        swap[c],swap[d] = d,c
    u,v = blocks[T][-1],blocks[T+1][-1]
    swap[u],swap[v] = v,u
    assert sorted(ring.values()) == sorted(swap.values()) == list(range(n))
    labels = {special,stitch,(u,v)} | {(a,c) for a,b,c,d in groups}
    assert len(labels)==M+3 and all(i!=j for i,j in labels)
    reserved = {i for i,j in labels}
    red = set([i for i in range(n) if i not in reserved][:r-1])
    assert len(red)==r-1
    # Scaled P0, row sums m.
    base = Counter()
    for b in blocks:
        for i,j in zip(b,b[1:]):
            base[i,j] += m
        for h in blocks:
            base[b[-1],h[0]] += 1
    assert sum(base[e] for e in labels) == m
    assert sum((i,j) in labels for i,j in ring.items()) == 1
    assert sum((i,j) in labels for i,j in swap.items()) == 1
    H = 64*n*L   # eta = 1/H
    den = H*m*M
    mass = Counter({e:(H-3)*M*k for e,k in base.items()})
    for i in range(n):
        for j in [i,ring[i],swap[i]]:
            mass[i,j] += m*M
    for a,b,c,d in groups:
        mass[a,b] -= m
        mass[b,c] -= m
        mass[a,c] += m
        mass[b,b] += m
    assert min(mass.values()) > 0 and labels <= mass.keys()
    row, col, delta = [0]*n, [0]*n, [0]*n
    w = 0
    for (i,j),k in mass.items():
        row[i] += k
        col[j] += k
        delta[i] += abs(k-base[i,j]*H*M)
        w += k*((i in red) or ((i,j) in labels))
    assert all(mass[i,i] > 0 for i in range(n))
    assert row == col == [den]*n and w == r*den
    assert 8*n*L*max(delta) <= den
    # Check a true completion from rotating each chain internally.
    truth = {i:j for b in blocks for i,j in zip(b,b[1:]+b[:1])}
    assert sorted(truth.values()) == list(range(n))
    assert all(mass[e] > 0 for e in truth.items())
    assert sum((i in red) or ((i,j) in labels) for i,j in truth.items()) == r

    # Strong connectivity, the directed circumference certificate and
    # the disjoint inconsistent triples.
    assert all(mass[v,ring[v]] for v in internal)
    repeats = {d for a,b,c,d in groups}
    rank = {}
    z = -1
    for i in internal:
        z += i not in repeats
        rank[i] = z
    mod = z+1
    assert mod == 3*T**3//8 and mod > 2*(4*L+1)
    for i,j in mass:
        if i not in U and j not in U:
            step = (rank[j]-rank[i])%mod
            assert 0 <= step <= 2
            if step == 0:
                assert (i,j) not in labels
    for a,b,c,d in groups:
        assert all(mass[e]>0 for e in [(a,b),(b,c),(a,c),(c,d),(d,c)])
        assert (a,b) not in labels and (b,c) not in labels and (a,c) in labels
        assert (c,d) not in labels and (d,c) not in labels
    lo,hi = renewal(T,L)
    if power:
        direct_lumped(T,L)
    print('T n L |U| triples circumference edges r =',T,n,L,m,M,mod,len(mass),r,
          'mix certificate',float(lo-F(1,8)),float(hi+F(1,8)))


if __name__ == '__main__':
    for t in (16,20,24):
        verify(t, power=(t==16))
