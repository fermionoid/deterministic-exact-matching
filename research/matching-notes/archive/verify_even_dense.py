"""Independent checks for Sections 52–55. No third party packages."""
from collections import Counter
from itertools import combinations,product
from random import Random
from sys import argv

from even_dense import _order,_repair,_split,even,partition,red_count
from verify_general_span import truth


def half_lengths(n,E):
    # Enumerate the binary incidence kernel using a triangular edge basis.
    pivots = {}
    kernel = []
    for e,(u,v) in enumerate(E):
        b = 1<<e
        x = (1<<u)^(1<<v)
        while x:
            p = x.bit_length()-1
            if p not in pivots:
                pivots[p] = x,b
                break
            y,d = pivots[p]
            x,b = x^y,b^d
        if not x:
            kernel.append(b)
    w = 0
    possible = {0}
    for i in range(1,1<<len(kernel)):
        w ^= kernel[(i&-i).bit_length()-1]
        possible.add(bin(w).count('1')//2)
    return possible


def check_parts(E,parts):
    assert sorted(e for C in parts for e in C)==list(range(len(E)))
    for C in parts:
        V = _order(E,C)
        assert len(C)%2==0 and all(
            set(E[e])=={V[i],V[(i+1)%len(C)]} for i,e in enumerate(C))


def check(n,E,stats,match=False):
    possible = half_lengths(n,E)
    N,F = _split(n,E)
    for L in (1,2,3,4):
        parts,swaps = partition(N,F,L)
        check_parts(F,parts)
        stats['partitions'] += 1
        stats['swaps'] += swaps
    G = [(i,j,1-b) for i,j in combinations(range(len(E)),2)
         for b in (0,1) if E[i][b]==E[j][b]]
    if match:
        assert truth(len(E),G)==possible
        stats['matching brute force'] += 1
    for r in range(-1,len(E)//2+2):
        info = {}
        U = even(n,E,2*r,info)
        stats[info['method']] += 1
        M = red_count(len(E),G,r)
        stats['targets'] += 1
        assert (U is not None)==(r in possible)==(M is not None),(n,E,r,U,M)
        if M is not None:
            assert len(U)==len(set(U))==2*r
            assert not any(d%2 for d in Counter(x for e in U for x in E[e]).values())
            assert sorted(x for e in M for x in G[e][:2])==list(range(len(E)))
            assert sum(G[e][2] for e in M)==r
            stats['witnesses'] += 1
    stats['graphs'] += 1


def fixture():
    n = 48
    E = [(i,(i+1)%n) for i in range(n)]
    tail = [tuple(range(n))]
    pieces = []
    for i in range(0,n,4):
        x,y = (i+5)%n,(i+7)%n
        start = len(E)
        E.extend([(i,x),(i+2,x),(i+2,y),(i,y)])
        pieces.append(tuple(range(start,start+4)))
    short = pieces[2:]
    count = _repair(n,E,8,short,tail)
    check_parts(E,pieces[:2]+short+tail)
    assert count and max(map(len,tail))<=n-8
    return count


def main():
    stats = Counter()
    stats['fixture swaps'] += fixture()
    rng = Random(520054)
    check(0,[],stats,True)
    check(8,[(i,4+j) for i in range(4) for j in range(4)],stats,True)
    check(2,[(0,1)]*8,stats,True)
    check(2,[(0,1)]*10,stats,True)
    for counts in product(range(7),repeat=4):
        a,b,c,d = counts
        if all(s in (4,6) for s in (a+b,c+d,a+c,b+d)):
            E = [(i//2,2+i%2) for i,k in enumerate(counts) for _ in range(k)]
            check(4,E,stats,len(E)<=12)
    for k in (3,4,5,6):
        for _ in range(60 if '--full' in argv else 8):
            E = []
            rows = [list(range(k)) for _ in range(4)]
            for row in rows:
                rng.shuffle(row)
                E += [(i,k+j) for i,j in enumerate(row)]
            rng.shuffle(E)
            check(2*k,E,stats,k<=3)
    for k in (4,5,6):
        check(2*k,[(i,k+(i+j)%k) for i in range(k) for j in range(4)],stats)
    for E in ([(0,1)]*2,[(0,1)]*5,[(0,1),(1,2),(2,0)]*2):
        try:
            even(3,E,2)
        except ValueError:
            stats['rejected'] += 1
        else:
            raise AssertionError("unpromised graph accepted")
    try:
        red_count(4,[(0,1,0),(2,3,0)],0)
    except ValueError:
        stats['rejected'] += 1
    else:
        raise AssertionError("unpromised matching instance accepted")
    print(stats)


if __name__=='__main__':
    main()
