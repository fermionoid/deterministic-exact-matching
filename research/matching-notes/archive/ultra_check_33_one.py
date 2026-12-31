"""Study one context that survives all but one pair of deletions and pins."""
from pathlib import Path
from itertools import combinations
from ultra_check_33_pins import oracle,pins

def data():
    lines=Path(__file__).with_name('ultra_check_33_one.txt').read_text().splitlines()
    return [tuple(map(int,s.split())) for s in lines if s[0].isdigit() and 'min' not in s]

def mask(V):
    return sum(1<<i for i in V)

def subsets(V,E):
    if not V:yield ();return
    a=min(V)
    for j,(b,c,*_) in enumerate(E):
        if a in (b,c) and b in V and c in V:
            for M in subsets(V-{b,c},E):yield (j,)+M

def total(E,M):
    return sum(E[i][2] for i in M),sum(E[i][3] for i in M)%2

def rows(E):
    N=12
    V=set(range(N))
    cost=oracle(N,E)
    for F in [()]+[(i,) for i in range(len(E))]:
        H=V-set(v for i in F for v in E[i][:2])
        for D in [()]+list(combinations(sorted(H),2)):
            t=cost(mask(H-set(D)))
            if t is None:continue
            M=t[1]|mask(F)
            if any(M&Y==Y for Y in (mask([6,7,8,9]),mask([9,10,11,6]))):
                yield F,D,[i for i in range(len(E)) if M>>i&1]
    cost.cache_clear()

def verify(E):
    A=sorted((total(E,M)[0],mask(M),total(E,M)[1]) for M in subsets(set(range(12)),E))
    assert A[0]==(0,63,0) and next(t for t in A if t[2])==(72,4032,1)
    print('perfect matchings',len(A),'ordinary ties',sum(t[0]==0 for t in A),
          'opposite ties',sum(t[0]==72 and t[2] for t in A))
    print('survivors',list(rows(E)))
    return A

def shrink(E):
    for j in range(len(E)-1,11,-1):
        H=E[:j]+E[j+1:]
        if len(list(rows(H)))<=1:E=H
    return E

if __name__=='__main__':
    E=data()
    verify(E)
    E=shrink(E)
    print('reduced',E[12:])
    verify(E)
    print('closest',sorted((total(E,M),sorted(M)) for M in subsets({3,4,5,6,7,8,10,11},E))[:8])
    print('full separation',pins(12,E,6,1)[:3])
