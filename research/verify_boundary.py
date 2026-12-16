"""Finite internal checks for the fixed-order limitation."""
from itertools import combinations
from random import Random

from order_boundary import Board, summary
from short_cycles import decode, verify


def general_witnesses():
    """Exercise the formula without allocating a large board."""
    count = 0
    for m,k in ((1,1),(2,2),(3,3),(2,8)):
        G = Board(m,k)
        for a in range(k*m+1):
            for b in range(k*m+1):
                t = G.d*a+G.length*b
                quotas = G.quotas(t)
                cols = [G.assigned(i,quotas) for i in range(G.n)]
                assert set(cols) == set(range(G.n))
                assert sum(G.edge(i,v) for i,v in enumerate(cols)) == t
                count += 1
        assert G.decode_count(1) is None
    return count


def direct(G, E, mask, center):
    """All assignments when k=1 are given by free rings and the center choice."""
    assert G.k==1
    if center is not None and mask>>center&1:
        return None
    out = []
    for j,(u,v,_) in enumerate(E):
        i = (u-1)//G.length
        h = (v-1)//G.length
        if not u or not v:
            use = (not u and not v and center is None) or (max(i,h)==center)
        elif i == center and (u-1)%G.length == 0:
            use = False
        else:
            use = int(u!=v) == (mask>>i&1)
        if use:
            out.append(j)
    verify(G.n,E,out)
    return tuple(out)


def compare_order(seed):
    """Compare one fixed order and all its prefix choices with the actual decoder."""
    G = Board(2,1)
    rng = Random(92109+seed)
    old = list(G.edges())
    rng.shuffle(old)
    rows = rng.sample(range(G.n),G.n)
    E = [(rows[x],y,w) for x,y,w in old]
    assignments = []
    for center in [None,*range(4)]:
        for mask in range(16):
            ids = direct(G,old,mask,center)
            if ids is None:
                continue
            cost = verify(G.n,E,ids)
            assert cost == mask.bit_count()*G.d + (mask>>2).bit_count()
            assignments.append((ids,mask,center,cost))
    ordinary = [M for M in assignments if M[2] is None]
    chain = {1:[], -1:[]}
    cases = 0
    for prefix in range(G.n+1):
        def initial(M):
            return tuple(sorted((E[j][0],j) for j in M[0] if E[j][0] < prefix))
        for sign in (1,-1):
            def key(M):
                return initial(M),sign*M[3]
            ref = min(ordinary,key=key)[1]
            chain[sign].append(ref)
            pins = tuple(rng.sample(range(len(E)),rng.randrange(4)))
            options = [M for M in assignments if set(pins) <= set(M[0])]
            answer = decode(G.n,E,pins,prefix,sign)
            cases += 1
            if not options:
                assert answer is None
                continue
            winner = next(M for M in options if M[0] == answer)
            assert key(winner)==key(min(options,key=key))
            mask, hub = winner[1:3]
            touched = {((max(old[j][:2])-1)//G.length) for j in pins}
            if hub is not None:
                touched.add(hub)
            assert all((mask^ref)>>i&1==0 for i in range(4) if i not in touched)
            assert (mask^ref).bit_count() <= len(pins)+1
    both = chain[1]+chain[-1][::-1]
    assert all(x & ~y == 0 for x,y in zip(both,both[1:]))
    return cases


if __name__ == "__main__":
    print(summary())
    print("quota constructions",general_witnesses())
    print("decoder comparisons",sum(compare_order(i) for i in range(4)))
