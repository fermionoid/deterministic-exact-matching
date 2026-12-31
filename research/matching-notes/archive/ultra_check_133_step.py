"""Round 133. Enumerate literal cyclic gaps, without using the mod 4 test to filter.
Standard Python 3.11. Point IDs are integers in [0,D).
"""
from collections import defaultdict
from itertools import combinations
from math import comb

def orders(D):
    return tuple(range(D)), tuple(2*i % D for i in range(D))

def positions(order):
    pos = [None]*len(order)
    for i,x in enumerate(order):
        assert pos[x] is None
        pos[x] = i
    return pos

def gaps(points,pos):
    w = sorted(pos[x] for x in points)
    return [b-a for a,b in zip(w,w[1:]+[w[0]+len(pos)])]

def legal(points,pa,pb):
    return all(g%2 for g in gaps(points,pa)) and all(g%2 for g in gaps(points,pb))

def masks(D,j,pa,pb):
    out=[]
    for points in combinations(range(D),j):
        if legal(points,pa,pb):
            out.append(sum(1<<x for x in points))
    # Independent count predicted by the proof, also for j=1.
    alpha = 1 if (D-j)%4==0 else 3
    units=(D-alpha*j)//4
    assert D*comb(units+j-1,j-1)==j*len(out)
    return out

def connected(ms):
    # Buckets give exactly the one-point exchange graph.
    buckets=defaultdict(list)
    by_mask=defaultdict(list)
    for x in ms:
        z=x
        while z:
            y=x^(z&-z)
            buckets[y].append(x)
            by_mask[x].append(y)
            z&=z-1
    seen={ms[0]}
    todo=[ms[0]]
    while todo:
        for y in by_mask[todo.pop()]:
            for x in buckets.pop(y,()):
                if x not in seen:
                    seen.add(x)
                    todo.append(x)
    return len(seen)==len(ms)

def attaining(D,k):
    p=(k-1)//2
    base=3*k-2 if (D-3*k)%4==2 else 3*k
    extra=D-base
    assert extra>=0 and extra%4==0
    if base==3*k-2:
        red=[3,3]*(p-1)+[7+extra]
        sol=[1,5]*(p-1)+[1,1,5+extra]
    else:
        red=[1,5]*(p-1)+[9+extra]
        sol=[3,3]*(p-1)+[3,3,3+extra]
    def to_set(gs):
        x=0
        out=set()
        for g in gs:
            out.add(x)
            x+=g
        assert x==D
        return out
    r,s=map(to_set,(red,sol))
    pa,pb=map(positions,orders(D))
    assert len(r)==k-2 and len(s)==k and len(r&s)==p
    assert legal(r,pa,pb) and legal(s,pa,pb)

def exhaustive(D,k):
    pa,pb=map(positions,orders(D))
    rs=masks(D,k-2,pa,pb)
    ss=masks(D,k,pa,pb)
    assert connected(rs)
    # E_A intersection E_B nonempty iff some k-set contains r.
    hits=[max((r&s).bit_count() for s in ss) for r in rs]
    assert max(hits)==(k-1)//2
    direct=hits.count(k-2)
    assert direct== (len(rs) if k==3 else 0)
    if (D-k)%4==0:
        assert min(hits)==max(hits)
    else:
        assert min(hits)==k//3
    if D==3*k:
        assert len(ss)==3
    print(D,k,len(rs),len(ss),direct,min(hits),max(hits))

if __name__=='__main__':
    print("D k |R-layer| |k-layer| direct min_best_overlap max_best_overlap")
    for k in (3,5,7):
        for D in range(3*k-2,3*k+5,2):
            exhaustive(D,k)
    for k in list(range(3,102,2))+[501,1001,5001]:
        for extra in (0,2,4,6,12,50,100,502):
            attaining(3*k-2+extra,k)
    print("explicit equalities verified:",53*8)

