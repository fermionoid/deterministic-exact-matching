"""Local sweeps. Reconstruct the forced move from a labelled matching, not a search."""
from ultra_check_31_jump import (bounds,bits,terminal,moves,oracle,exact,incident,direct,
                                 combinations,product,Counter,witness)

def pairings(V):
    if not V:
        yield ()
        return
    a=min(V)
    for b in sorted(V-{a}):
        for pairs in pairings(V-{a,b}):
            yield ((a,b),)+pairs

def partial(n):
    D=[bits(0,2*j)|bits(2*j+1,2*n) for j in range(n+1)]
    sub={}
    for j,Y in enumerate(D):
        for a in range(n+1):
            for X in combinations(Y,a):
                sub.setdefault(frozenset(X),[]).append(j)
    for P,T in sub.items():
        l,r=bounds(n,P)
        assert T==list(range(l,r+1))
    return sub

def forward(n):
    lookup=partial(n)
    V=frozenset(range(2*n+1))
    stat=Counter()
    for h in sorted(V):
        for pairs in pairings(V-{h}):
            # -1 path, 0 blue chord, 1 red chord, including parallel path edges.
            for colors in product(*[(-1,0,1) if a+1==b else (0,1) for a,b in pairs]):
                E=[(a,b,c) for (a,b),c in zip(pairs,colors) if c>=0]
                Y=frozenset(a for (a,b),c in zip(pairs,colors) if c<0)
                t=sum(c for _,_,c in E)+sum(e%2==0 for e in Y)
                for k in range(len(Y)+1):
                    for X in combinations(Y,k):
                        P=frozenset(X)
                        if P not in lookup:continue
                        l,r=bounds(n,P)
                        H=(h,t,l,r,k)
                        stat['states with solution']+=1
                        if terminal(*H[:4]):
                            stat['stop']+=1
                            continue
                        direction=direct(*H[:4])
                        if h==2*t:stat['false early stop opportunity']+=1
                        if direction!=direct(h,t,0,n):stat['changed direction']+=1
                        if h==2*min(r,max(t,l)):stat['tie']+=1
                        assert E
                        ends=[(a,b,i) for i,(u,v,_) in enumerate(E) for a,b in ((u,v),(v,u))
                              if direction*(a-h)>0]
                        a,b,i=min(ends,key=lambda w:abs(w[0]-h))
                        p,q=sorted((a,h))
                        J,Q,z=next((J,Q,z) for J,Q,z in moves(n,E,H,P) if z[:2]==(i,a))
                        assert bits(p+1,q-1)<=Y
                        Ynew=(Y-bits(p+1,q-1))|bits(p,q)
                        assert Q<=Ynew and Q in lookup
                        assert sum(e%2==0 for e in Ynew)+sum(c for j,(_,_,c) in enumerate(E) if j!=i)==J[1]
                        assert set(j for e in P for j in (e,e+1))|set(range(p,q+1))==set(j for e in Q for j in (e,e+1))
                        stat['forced moves']+=1
    return stat

def allowed(n):
    lookup=partial(n)
    V=frozenset(range(2*n+1))
    stat=Counter()
    E=[(x,y,c) for x,y in combinations(sorted(V),2) for c in range(2)]
    for P,T in lookup.items():
        for h in V:
            if incident(P,h):continue
            for t in range(n+1):
                H=(h,t,T[0],T[-1],len(P))
                for J,Q,(idx,a,b,p,q) in moves(n,E,H,P):
                    assert Q in lookup and not incident(Q,b)
                    assert J[2:]==(lookup[Q][0],lookup[Q][-1],len(Q))
                    assert P<=(Q-bits(p,q))|bits(p+1,q-1)
                    x,y,c=E[idx]
                    assert J[1]-sum(e%2==0 for e in bits(p,q))+sum(e%2==0 for e in bits(p+1,q-1))+c==t
                    stat['allowed moves']+=1
    return stat

def boundary():
    yes=[
        (8,[(0,7,0),(5,11,0),(9,16,1),(6,10,0)],8,3),
        (5,[(0,5,0),(1,4,0),(7,10,0)],6,2),
        (8,[(0,7,0),(5,10,0),(9,16,1),(6,13,1)],8,3),
    ]
    for n,E,h,t in yes:
        A=oracle(n,E)[h,t]
        T=exact(n,E,h,t)
        assert len(A)==len(T)==1 and A[0]==witness(n,E,h,t,T[0])==frozenset(range(len(E)))
        if n==8:assert not exact(n,E,h,t,"unclipped")
        P=frozenset();H=h,t,0,n,0
        route=[]
        for z in T[0]:
            route.append((H,sorted(P),z))
            (H,P),=[(J,Q) for J,Q,w in moves(n,E,H,P) if w==z]
        print('unique route',route,'end',H,sorted(P))
    A=5,[(3,5,0),(0,7,0),(4,10,1)],6,2
    one=exact(*A)
    two=exact(*A,"unclipped")
    assert len(one)==len(two)==1 and one[0][-1][1:3]==(10,4) and two[0][-1][1:3]==(4,10)
    print("different routes under altered rule",one,two)
    n,E,h,t=5,[(0,7,0),(3,10,0)],8,3
    assert not oracle(n,E)[h,t] and not exact(n,E,h,t)
    H,P=(h,t,0,n,0),frozenset()
    for i in (0,1):
        (H,P),=[(J,Q) for J,Q,z in moves(n,E,H,P) if z[0]==i]
    assert H==(10,5,2,3,3) and not terminal(*H[:4])
    print('wrong stop',H,sorted(P))
    n,E,h,t=4,[(0,3,1),(5,8,1)],2,2
    O=oracle(n,E)
    assert {r for u,r in O if u==h}=={1,3}
    assert not exact(n,E,h,t)
    bad=exact(n,E,h,t,'no_inner')
    assert bad==(((0,3,0,2,3),(1,5,8,0,5)),)
    print('wrong interior',bad)
    # A non-optimal solution can be skipped by immediate termination.
    n,E,h,t=1,[(0,1,1)],2,1
    assert len(oracle(n,E)[h,t])==2 and exact(n,E,h,t)==((),)

if __name__=='__main__':
    boundary()
    for n in range(5):print('n',n,dict(forward(n)),flush=True)
    for n in range(1,7):print('n',n,dict(allowed(n)),flush=True)
