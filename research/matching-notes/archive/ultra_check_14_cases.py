"""Explicit stress cases, including both endpoint windows and nontrivial detours."""
from itertools import combinations
from collections import Counter
from ultra_check_14_exhaust import (paper, near, all_pm, cost, check_witness,
                                     expected_ends, active)


def forbidden(n,E,b=0):
    V=frozenset(range(n))
    true=near(n,E)
    assert active(true,E)==V
    spectrum={cost(m,E) for h in true for m in true[h] if h!=b}
    J={cost(m,E) for m in true.get(b,[])}
    result=paper.avoid(n,E,b)
    assert set(result)==spectrum
    check_witness(result,E,V,b)
    return J,spectrum,set(true)


def prism(offset):
    a,b,c,d,e,f=range(offset,offset+6)
    return [(a,b,0),(b,c,0),(c,a,0),(d,e,0),(e,f,0),(f,d,0),
            (a,d,1),(b,e,1),(c,f,1)]


def threshold(count=3,reverse=False):
    # b=0, b-1-2-3-4-b, b-5-6-b. Vertex 6 also connects to every prism vertex.
    n=7+6*count
    E=[(0,1,0),(1,2,1),(2,3,0),(3,4,1),(4,0,0),
       (0,5,1),(5,6,0),(6,0,1)]
    for i in range(count):E.extend(prism(7+6*i))
    E.extend((6,v,1) for v in range(7,n))
    if reverse:E=[(u,v,1-c) for u,v,c in E]
    J,S,D=forbidden(n,E)
    assert len(D)==n
    t=max(J) if reverse else min(J)
    sol=paper.Solver(n,E)
    V=sol.V
    assert t not in sol.interior(V,0,sol.pm(V-{0}),sol.pm(V-{0},True))
    lowonly=set();singleonly=set();full=set()
    # Test both minimum AND maximum completions, for all single pins.
    witnesses=[]
    for e,(u,v,c) in enumerate(E):
        if 0 not in (u,v):continue
        j=u^v
        U,C=sol.split(V-{0,j})
        fixed=all_pm(C,E)
        F={cost(M,E) for M in fixed}
        L={cost(M,E) for h in U for M in all_pm(U-{h},E)}
        W=sol.ends(C)
        assert set(W)==expected_ends(C,E)
        pinvals={min(F),max(F)}
        for k,(a,b,w) in enumerate(E):
            if {a,b}<=C:
                vals={cost(M,E) for M in fixed if k in M}
                if vals:pinvals.update([min(vals),max(vals)])
        lowonly.update(c+x+y for x in L for y in [min(F),max(F)])
        singleonly.update(c+x+y for x in L for y in pinvals)
        full.update(c+x+y for x in L for y in W)
        if t in {c+x+y for x in L for y in W}:
            witnesses.append((j,sorted(L),sorted(F),sorted(pinvals),sorted(W)))
    assert t in S and t in full and t not in lowonly
    if count>=3:assert t not in singleonly
    print('threshold',n,'reversed',reverse,'J',sorted(J),'avoid',sorted(S),
          't',t,'branches',witnesses,flush=True)


def cycles(deltas,guard):
    # Prescribe disjoint alternating cycles of chosen increments in J.
    # For an increment of 1 the two competing edges are parallel.
    E=[];M=set();N=set()
    v=1
    if guard:
        E=[(1,2,1),(0,1,0)]
        M.add(0);N.add(0);v=3
    head=2 if guard else 0
    for delta in deltas:
        s=max(delta,1)
        for i in range(s):
            M.add(len(E));E.append((v+2*i,v+2*i+1,0))
            N.add(len(E));E.append((v+2*i+1,v+(2*i+2)%(2*s),int(delta>0)))
        E.extend((head,u,0) for u in range(v,v+2*s))
        v+=2*s
    J,S,D=forbidden(v,E)
    sol=paper.Solver(v,E)
    V=sol.V
    M=frozenset(M);N=frozenset(N)
    assert cost(M,E)==min(J) and cost(N,E)==max(J)
    def walk(X,C,path=None):
        out=list(sol.flip(V,X,C,path))
        for Y in out:
            assert len(X^Y)==2 and abs(cost(X,E)-cost(Y,E))<=1
            check_witness({cost(Y,E):Y},E,V-{sol.hole(V,Y)})
            X=Y
        assert all(sol.hole(V,y)!=0 for y in out[:-1])
        assert sol.hole(V,out[-1])==0
        return [(cost(y,E),sol.hole(V,y)) for y in out]
    solved=sol.interior(V,0,M,N)
    assert set(range(min(J)+1,max(J)))<=set(solved)<=S
    check_witness(solved,E,V,0)
    steps=[C for C in sol.cycles(M,N) if cost(C&N,E)>cost(C&M,E)]
    if len(steps)<2:
        if steps:walk(M,steps[0])
        return
    C,F=steps[:2]
    X=M^C;Y=M^F
    t=cost(X,E)
    first=walk(M,C)
    assert all(c!=t for c,h in first if h!=0)
    if cost(Y,E)==t:
        idx,path=sol.entrance(V,X,[C,F])
        cycle=(C,F)[idx]
        traces=[walk(Z,cycle,path) for Z in [X,Y]]
    else:
        traces=[walk(M,F),walk(Y,C)]
    assert any(c==t and h!=0 for seq in traces for c,h in seq)
    print('cycles',deltas,'guard',guard,'t',t,'first',first,'repairs',traces)


def boundary():
    E=[(0,1,0),(0,2,0),(0,3,1),(0,4,1),(1,2,1),(3,4,0)]
    assert forbidden(5,E)==({1},{0,2},set(range(5)))
    for k in range(2,7):
        for d in [0,1]:
            E=[(i+1,(i+1)%(2*k)+1,i%2) for i in range(2*k)]
            E.extend((0,i+1,d) for i in range(2*k))
            assert forbidden(2*k+1,E)==({0,k},set(range(d,d+k)),set(range(2*k+1)))
    print('coincident and both one-sided endpoint families OK')
    # Connected H, but the 4-cycle is a frozen component.
    E=[(0,1,0),(1,2,0),(1,3,0),(3,4,0),(4,5,1),(5,6,0),(6,3,1)]
    A=near(7,E)
    assert set(A)=={0,2} and all({cost(x,E) for x in B}=={0,2} for B in A.values())
    try:paper.avoid(7,E,0)
    except ValueError:pass
    else:raise AssertionError('coverage violation accepted')
    # H-b impossible, so all original near-matchings survive.
    assert forbidden(3,[(0,1,0),(0,2,1)])== (set(),{0,1},{1,2})
    # Mixed nonexceptional spokes. Ignoring extra copies loses cost 1.
    E=[(u,v,0) for u,v in combinations(range(4),2)]+[(0,1,1),(0,2,1)]
    assert {cost(m,E) for m in all_pm(range(4),E)}=={0,1}
    assert set(paper.hub(4,E[:6],0,3,0))=={0}
    try:paper.hub(4,E,0,3,0)
    except ValueError:pass
    else:raise AssertionError('mixed spokes accepted')
    print('condition failures and missing forbidden hole OK')


def windows():
    # Five alternating 4-cycles sharing the same external apex b, with
    # b adjacent to every other vertex. Four extreme windows alone miss 4,5.
    E=[]
    for i in range(5):
        a=4*i+1
        E += [(a+j,a+(j+1)%4,j%2) for j in range(4)]
    E += [(0,v,0) for v in range(1,21)]
    J,S,D=forbidden(21,E)
    assert J==set(range(0,11,2)) and S==set(range(10)) and len(D)==21
    sol=paper.Solver(21,E);V=sol.V
    outer=set()
    for j in range(1,21):
        U,C=sol.split(V-{0,j})
        left=set(sol.active(U));right=set(sol.ends(C))
        assert left=={0,1} and right=={0,2,6,8}
        outer.update(x+y for x in left for y in right)
    M=sol.pm(V-{0});N=sol.pm(V-{0},True)
    inside=sol.interior(V,0,M,N)
    assert S-outer=={4,5} and {4,5}<=set(inside)
    print('five squares',sorted(J),sorted(S),'windows miss',sorted(S-outer))


def hub_ends():
    for rev in [0,1]:
        # H-b is an alternating 6-cycle with a cheaper parallel copy
        # of one red edge. The extra hub color is used only at b.
        E=[(i+1,(i+1)%6+1,i%2) for i in range(6)]+[(2,3,0)]
        E += [(0,v,0) for v in range(1,7)]
        E += [(7,v,0) for v in range(1,7)]+[(0,7,1)]
        E=[(u,v,w^rev) for u,v,w in E]
        A,S,D=forbidden(7,E[:13])
        v=1 if rev else 3
        truth=all_pm(range(8),E)
        assert set(D)==set(range(7))
        assert all(len(E)-1 in m for m in truth if cost(m,E)==v)
        assert v-rev not in S and v-(1-rev) in A-{min(A),max(A)}
        rows=paper.hub(8,E,7,0,rev)
        assert set(rows)=={cost(m,E) for m in truth} and v in rows
        check_witness(rows,E,set(range(8)))
        print('hub interior of J needed',rev,sorted(A),sorted(S),v,rows[v])


def missing_join():
    # All four endpoint windows plus the natural order of the positive
    # cycles, without the equal-increment repair, still miss exactly 6.
    E=[]
    for i in range(6):
        a=4*i+1
        E.extend((a+j,a+(j+1)%4,j%2) for j in range(4))
    E.extend((0,v,int(v>12)) for v in range(1,25))
    J,A,D=forbidden(25,E)
    assert len(D)==25 and J==set(range(0,13,2)) and A==set(range(13))
    s=paper.Solver(25,E);V=s.V
    M=s.pm(V-{0});N=s.pm(V-{0},True)
    plain=set(); outer=set()
    for C in s.cycles(M,N):
        plain.update(s.value(q) for q in s.flip(V,M,C) if s.hole(V,q)!=0)
        M=M^C
    for j in range(1,25):
        U,F=s.split(V-{0,j})
        outer.update(x+y+int(j>12) for x in s.active(U) for y in s.ends(F))
    assert A-plain==A-(outer|plain)=={6}
    assert 6 in s.interior(V,0,s.pm(V-{0}),N)
    print('six squares',sorted(plain),sorted(outer),'repair needed for 6')


if __name__=='__main__':
    boundary()
    windows()
    missing_join()
    hub_ends()
    for d in [[2],[1,1],[1,2],[2,1],[2,2],[0,1,1,0],[5,5,1]]:
        for g in [False,True]:cycles(d,g)
    for r in [False,True]:
        threshold(3,r)
        threshold(4,r)
