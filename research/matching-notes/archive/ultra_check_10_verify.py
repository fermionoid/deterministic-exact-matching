"""Verify the explicit witnesses by enumerating all edge-numbered perfect matchings."""
from itertools import combinations
from functools import reduce
from operator import xor
from random import Random
from ultra_check_10_lines import pm, separator


def bits(x):
    return [i for i in range(x.bit_length()) if x >> i & 1]


def parity(x):
    return len(bits(x)) % 2


def path_case(M):
    n = len(M)
    E = M + [(i,i+1) for i in range(2*n-1)]
    A = (1<<n)-1
    S = pm(2*n, E)
    D = {A^(A&x): x for x in S}
    assert len(S) == len(D) and D.pop(0) == A
    assert all(x & y for x,y in combinations(D,2))
    # If some symmetric difference had multiple cycles, flipping its individual
    # components would violate the preceding check.
    for k in range(1,n+1):
        pins=[c for c in combinations(range(n),k)
              if all(any(d>>j&1 for j in c) for d in D)]
        if pins:
            break
    print(2*n, 'vertices, removed M masks',sorted(D),
          'tau',k,'count',len(pins),'first',pins[0])
    return A,E,D,pins


def examples():
    M = [(0,4),(1,8),(2,11),(3,14),(5,15),(6,10),(7,12),(9,13)]
    A,E,D,pins = path_case(M)
    assert pins == [(1,5),(2,7),(3,6)]
    assert set(D) == {139,251,255,95,70,230,60,236,224}
    assert parity(A&81) == 1 and all(not parity(z&81) for z in D.values())
    c = {139:1,251:-1,255:-1,95:1,60:1,236:-1,224:2}
    assert sum(c.values()) == 2
    for e in range(len(E)):
        assert sum(v*((D[d]>>e)&1) for d,v in c.items()) == 2*((A>>e)&1)
    print('verified affine identity on all',len(E),'edges')
    M = [(10,14),(1,4),(2,17),(13,18),(0,6),(7,12),(15,19),(5,9),(3,11),(8,16)]
    A,E,D,pins = path_case(M)
    assert len(D) == 19 and len(pins)==36 and pins[0]==(0,1,5)
    cert = [447,251,751,143,804]
    assert reduce(xor,(D[d]^A for d in cert)) == 0
    assert separator(z^A for z in D.values()) is None
    print('verified odd xor obstruction on all',len(E),'edges')


def path_pm(a,b):
    # Path vertices [a,b), edge index i joins i to i+1.
    assert b>=a and (b-a)%2==0
    return sum(1<<i for i in range(a,b,2))


def small_counts():
    # No alternating-cycle traversal or switching. Enumerate complete-graph
    # matchings first, then every perfect matching of each resulting graph.
    expected=[(0,0,0),(0,0,0),(1,1,1),(11,11,11),(105,105,100),(1204,1039,844)]
    for n,want in enumerate(expected,1):
        E=list(combinations(range(2*n),2))
        P=[(i,i+1) for i in range(2*n-1)]
        A=(1<<n)-1
        counts=[0,0,0]
        for m in pm(2*n,E):
            M=[E[i] for i in bits(m)]
            D=[x^A for x in pm(2*n,M+P) if x!=A]
            if any(len(bits(d&A))<3 for d in D):
                continue
            counts[0]+=1
            if any(not (d&e&A) for d,e in combinations(D,2)):
                continue
            counts[1]+=1
            if separator(D) is not None:
                counts[2]+=1
        assert tuple(counts)==want
        print('independent path counts',n,counts)


def compress_test():
    rng=Random(852752)
    stats=[0]*5
    for n in range(2,11,2):
        for _ in range(400):
            E=[(i,i+1) for i in range(n-1)]
            costs=[0]*(n-1)
            for j in range(rng.randrange(2*n+1)):
                E.append(tuple(sorted(rng.sample(range(n),2))))
                costs.append(rng.choice([0,0,1,4,1<<100]))
            p=rng.getrandbits(len(E))
            A=pm(n,E)
            P=(1<<(n-1))-1
            def score(z):
                return sum(costs[i] for i in bits(z)),len(bits(z&~P))
            for tag in [0,1]:
                choices=[z for z in A if parity(z&p)==tag]
                if not choices:
                    continue
                optimum=min(map(score,choices))
                for z in choices:
                    if score(z)!=optimum:
                        continue
                    stats[0]+=1
                    chords=bits(z&~P)
                    if not chords:
                        stats[1]+=1
                        assert z==path_pm(0,n)
                        continue
                    R=sorted(v for e in chords for v in E[e])
                    edges=[tuple(R.index(v) for v in E[e]) for e in chords]
                    q=sum(((p>>e)&1)<<j for j,e in enumerate(chords))
                    changes=[]
                    K=path_pm(0,R[0])|path_pm(R[-1]+1,n)
                    for j,(a,b) in enumerate(zip(R,R[1:])):
                        K|=path_pm(a+1,b)
                        delta=path_pm(a,b+1)^path_pm(a+1,b)
                        q|=parity(p&delta)<<len(edges)
                        edges.append((j,j+1))
                        changes.append(delta)
                    stats[2]+=parity(K&p)
                    stats[3]+=int(len(edges)>len(set(edges)))
                    m=(1<<len(chords))-1
                    lifted=set()
                    for x in pm(len(R),edges):
                        w=K
                        for i in bits(x):
                            w^=1<<chords[i] if i<len(chords) else changes[i-len(chords)]
                        assert w in A and w not in lifted
                        assert (w==z)==(x==m)==(parity(x&q)==parity(m&q))
                        assert parity(p&w)==(parity(p&K)^parity(x&q))
                        assert score(w)[0]<=optimum[0]
                        assert x==m or score(w)[1]<optimum[1]
                        lifted.add(w)
                        stats[4]+=1
                    assert lifted=={w for w in A if not w&~(P|z)}
    print('optima, no chord, odd offset, parallel, lifts',stats)


if __name__ == '__main__':
    examples()
    compress_test()
    small_counts()
