"""Independently enumerate small exposures and spectra (Python 3.9+)."""
from collections import Counter
from itertools import combinations,product
from random import Random
from odd_layers import boxes, solve, Shore
from verify_exposure import costs, subsets


def verify_boxes(n,E,ports,stats):
    S = Shore(n,E,ports)
    T = [(u,v,0) for u,v in E]
    valid = set()
    for X in subsets(ports):
        if costs(frozenset(range(n))-set(X),T):
            valid.add(frozenset(X))
    assert S.d==max(map(len,valid),default=-1)
    covered = set()
    for B in boxes(S,True,stats):
        trans = {frozenset(x) for x in product(*B)}
        assert all(len(X)==len(B) for X in trans)
        if trans<=valid:
            covered.update(trans)
            stats['sound boxes'] += 1
            if len(trans)>1:
                stats['nontrivial sound boxes'] += 1
        else:
            stats['unsound candidates'] += 1
            if trans & valid:
                stats['mixed candidates'] += 1
    assert covered==valid,(n,E,ports,valid-covered)
    stats['shores'] += 1
    stats['exposures'] += len(valid)


def verify(n,E,cells,stats,force=True):
    T = costs(frozenset(range(n)),E)
    local = Counter()
    out = solve(n,E,cells,force,local)
    assert set(out)==T,(n,E,cells,out,T)
    for c,ids in out.items():
        assert sorted(x for i in ids for x in E[i][:2])==list(range(n))
        assert sum(E[i][2] for i in ids)==c
    stats['graphs'] += 1
    stats['witnesses'] += len(out)
    stats['failed lifts'] += local['failed lifts']
    if len(out)>1:
        stats['multivalued'] += 1


def sample(rng,n):
    cells = []
    vertices = list(range(n))
    rng.shuffle(vertices)
    while vertices:
        k = rng.choice([1]*6+[i for i in (3,5) if i<=len(vertices)])
        h = rng.choice([-2,-1,0] if k>1 else [-2,-1,0,1,1,2,2])
        cells.append((h,vertices[:k]))
        del vertices[:k]
    owner = {v:i for i,(h,B) in enumerate(cells) for v in B}
    E = []
    for u,v in combinations(range(n),2):
        i,j = owner[u],owner[v]
        cap = 0 if i==j else cells[i][0]+cells[j][0]
        if cap<0:
            continue
        if rng.random()<(0.7 if i==j else 0.42):
            E.append((u,v,rng.randrange(cap+1)))
            if rng.random()<0.2:
                E.append((v,u,rng.randrange(cap+1)))
    if n:
        E.append((0,0,1<<80))
    return E,cells


def separated(q):
    cells = []
    E = []
    pos = list(range(q+2))
    high = list(range(q+2,2*q+4))
    cells.extend((1,[v]) for v in pos)
    cells.extend((2,[v]) for v in high)
    E.extend((u,v,1) for u,v in combinations(pos+high,2))
    n = 2*q+4
    for h in (-2,-1):
        for i in range(q):
            B = list(range(n,n+5))
            n += 5
            cells.append((h,B))
            E.extend((u,v,0) for u,v in zip(B,B[1:]+B[:1]))
            E.extend((u,v,2+h) for u,v in product(high,B))
            if h==-1:
                E.extend((u,v,0) for u,v in product(pos,B))
    return n,E,cells


def main():
    stats = Counter()
    rng = Random(9293)
    for n in range(5):
        for E in subsets(list(combinations(range(n),2))):
            for ports in subsets(list(range(n))):
                verify_boxes(n,E,list(ports),stats)
    for n in range(5,10):
        for _ in range(125):
            ports = rng.sample(range(n),rng.randint(1,min(n,6)))
            E = [e for e in combinations(range(n),2) if rng.randrange(3)==0]
            verify_boxes(n,E,ports,stats)
    print(stats,flush=True)
    stats = Counter()
    for n in (0,2,4,6,8,10):
        for _ in range(180):
            E,cells = sample(rng,n)
            verify(n,E,cells,stats)
            if n in (6,8,10):
                verify(n,E,cells,stats,False)
    M = 2**250
    verify(6,[(0,1,0),(2,3,0),(4,5,0),(2,4,1),(3,5,0)],
           [(M,[0]),(-M,[1]),(17,[2]),(-17,[3]),(18,[4]),(17,[5])],stats,False)
    verify(4,[(0,1,0),(2,3,3)],[(M,[0]),(-M,[1]),(3,[2]),(0,[3])],stats)
    verify(4,[],[(M,[0]),(1,[1]),(-M+1,[2]),(-2,[3])],stats)
    print(stats,flush=True)
    for q in (1,2,3):
        n,E,cells = separated(q)
        local = Counter()
        ans = solve(n,E,cells,False,local)
        if q==1:
            assert set(ans)==costs(frozenset(range(n)),E)
        assert set(ans)==set(range(4 if q==1 else 5))
        print(q,sorted(ans),local,flush=True)


if __name__=='__main__':
    main()
