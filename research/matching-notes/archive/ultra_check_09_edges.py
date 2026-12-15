"""Small examples to distinguish the promises and the local checks, by literal edge subsets."""
from itertools import combinations


def solutions(n,E):
    for M in combinations(range(len(E)),n//2):
        unmatched=set(range(n))
        cost=tag=0
        for i in M:
            a,b,c,p=E[i]
            if a not in unmatched or b not in unmatched:
                break
            unmatched-=set((a,b))
            cost+=c
            tag^=p
        else:
            yield M,next(iter(unmatched),None),cost,tag


def show(n,E):
    rows=sorted(solutions(n,E))
    print('n',n,'PM/hole/cost/parity',rows)
    return rows


if __name__=='__main__':
    parallel=[(0,1,-3,0),(1,2,-3,0),(2,0,-3,0),(0,1,2,1)]
    rows=show(3,parallel)
    assert [r for r in rows if r[-1]==1]==[((3,),2,2,1)]
    two_exits=[(0,1,0,0),(1,2,0,0),(2,0,0,0),(3,4,0,1),(0,3,0,1),(1,4,0,1)]
    rows=show(5,two_exits)
    assert {r[1] for r in rows}==set(range(5)) and {r[2] for r in rows}=={0}
    assert [r for r in rows if r[-1]==0]==[((4,5),2,0,0)]
    assert all(p==1 for _,_,_,p in solutions(3,[(0,1,0,1),(2,0,0,1),(2,1,0,1)]))
    spoke=[(0,1,0,0),(0,1,0,1)]
    assert {r[-1] for r in show(2,spoke)}=={0,1}
    assert {r[-1] for r in solutions(2,spoke[:1])}=={0}
    E=[(1,2,2,0),(0,2,-3,1),(0,1,5,0),(1,2,5,1),(0,2,4,0)]
    rows=show(3,E)
    best=[min((c,p) for _,h,c,p in rows if h==v) for v in range(3)]
    h=[c for c,p in best]
    ell=[p for c,p in best]
    new=[(a,b,c+h[a]+h[b],p^ell[a]^ell[b]) for a,b,c,p in E]
    transformed=show(3,new)
    for (M,v,c,p),(N,u,d,r) in zip(rows,transformed):
        assert (M,v)==(N,u)
        assert d==c+sum(h)-h[v]
        assert r==p^(sum(ell)%2)^ell[v]
    assert min(d for _,_,d,r in transformed if r==(1^sum(ell)%2))==7
    assert min(c-h[v] for M,v,c,p in rows if p!=ell[v])==3
    # Use o=3, one spoke of cost -h[v] and label ell[v] for every possible hole.
    augmented=E+[(v,3,-h[v],ell[v]) for v in range(3)]
    aux=show(4,augmented)
    assert all(any(len(E)+v in ids and c==0 for ids,_,c,p in aux) for v in range(3))
    assert min(c for ids,_,c,p in aux if p)==3
