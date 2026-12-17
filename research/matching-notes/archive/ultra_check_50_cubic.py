"""Exact low-order audit, all r=3 witnesses on <=12 vertices, parallel copies included.
If an odd row M cannot be taken with unit coefficient, b-M has an odd circuit.
Check all possible marked such circuits plus an arbitrary matching M.
"""
from itertools import combinations
from collections import Counter
def pairings(V):
    if not V:
        yield ()
        return
    a,*rest=V
    for b in rest:
        for R in pairings([x for x in rest if x!=b]):
            yield ((a,b),)+R
def components(sizes):
    j=0
    for k in sizes:
        yield tuple(range(j,j+k))
        j+=k
def bit(i):return 1<<i
def graphmatch(E,n):
    inc=[[] for _ in range(n)]
    for j,(a,b) in enumerate(E):
        inc[a].append((b,bit(j)))
        inc[b].append((a,bit(j)))
    def rec(S):
        if not S:
            yield 0
            return
        a=(S&-S).bit_length()-1
        for b,e in inc[a]:
            if S&bit(b):
                for R in rec(S^bit(a)^bit(b)):yield R|e
    return list(rec(bit(n)-1))
def span(target,rows):
    B={}
    for x in rows:
        while x:
            k=x&-x
            if k not in B:
                B[k]=x
                break
            x^=B[k]
    while target:
        k=target&-target
        if k not in B:return False
        target^=B[k]
    return True
def verify(n,E):
    goal=((1<<(n//2))-1)<<n
    inc=[0]*n
    for j,(a,b) in enumerate(E):
        inc[a]|=bit(j)
        inc[b]|=bit(j)
    assert all(v.bit_count()==3 for v in inc)
    tight,near=set(),set()
    for k in (3,5):
        for T in combinations(range(n),k):
            D=0
            for a in T:D^=inc[a]
            h=D.bit_count()
            if h<3:return 'b infeasible'
            if h==3:
                if (goal&D).bit_count()!=1:return 'M not in J'
                tight.add(D)
            if h==5:near.add(D)
    R=[w for w in graphmatch(E,n) if all((w&D).bit_count()==1 for D in tight)]
    assert goal in R
    removable=[w for w in R if all((w&D).bit_count()<=3 for D in near)]
    assert goal not in removable
    if span(goal,removable):return 'unit rows suffice'
    feasible=[w for w in R if all((w&D).bit_count()+(goal&D).bit_count()<=6 for D in near)]
    assert goal not in feasible
    assert span(goal,removable+feasible),(E,R,goal)
    return 'half-pair needed'
def run(sizes):
    n=sum(sizes)
    parts=list(components(sizes))
    base=[(a,C[(j+1)%len(C)]) for C in parts for j,a in enumerate(C)]
    counts=Counter()
    for M in pairings(list(range(n))):
        # Every odd circuit of b-M must send at least five M edges outside.
        if any(sum((a in C)^(b in C) for a,b in M)<5 for C in parts if len(C)%2):
            counts['odd circuit fails']+=1
            continue
        counts[verify(n,base+list(M))]+=1
    print(sizes,sorted(counts.items()),sum(counts.values()))
if __name__=='__main__':
    for s in ((5,5),(5,7),(5,5,2)):run(s)
