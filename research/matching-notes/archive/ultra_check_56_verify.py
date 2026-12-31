"""Edge-level witnesses for the prism, and two explicit port constructions."""
from itertools import combinations
from ultra_check_56_ports import solve
def e(a,b):
    assert a!=b
    return (min(a,b),max(a,b))
def pairings(E,V):
    if not V:yield set();return
    a=min(V)
    for b in sorted(V-{a}):
        z=e(a,b)
        if z in E:
            for P in pairings(E,V-{a,b}):yield P|{z}
def prism():
    M={(0,3),(1,4),(2,5),(6,7)}
    T={(0,3),(6,7)}
    E=M|{(0,1),(0,2),(1,6),(2,7),(3,4),(3,5),(4,5)}
    P=list(pairings(E,set(range(8))))
    assert len(P)==4 and [Q for Q in P if T<=Q]==[M]
    assert all(any(m in Q and Q!=M for Q in P) for m in M)
    assert max(len(T-Q) for Q in P)==1
    print('prism',sorted(sorted(M-Q) for Q in P))
def example(n,free,one,arcs):
    # For each group, three vertices 6i+a on top and 6i+3+a below.
    V=set(range(6*n));D=sorted({a*a%n for a in range(1,n)})
    assert set(D).isdisjoint({n-a for a in D}) and len(D)==n//2
    def top(i,a):return 6*i+a
    def bot(i,a):return 6*i+3+a
    def spoke(i,a):return e(top(i,a),bot(i,a))
    def colour(i,j):return D.index((j-i)%n)%3
    M={spoke(i,a) for i in range(n) for a in range(3)}
    E=M.copy()
    for i in range(n):
        E.update(e(top(i,a),top(i,b)) for a,b in combinations(range(3),2))
        for d in D:
            j=(i+d)%n
            E.update(e(bot(i,colour(i,j)),bot(j,a)) for a in range(3))
    double=sorted(set(range(n))-set(free)-set(one))
    W={spoke(i,a) for i in double for a in [0,1]}|{spoke(i,a) for i,a in one.items()}
    # Check forcing directly in the original six-vertex blocks.
    R=V-{v for z in W for v in z}
    assert list(pairings(E,R))==[M-W]
    def proper_triangle(P):
        # directed cycles in the orientation
        F=set()
        for j,i in enumerate(P):
            a=colour(i,P[(j+1)%len(P)])
            b=one.get(i,0)
            if b==a:b=(a+1)%3
            F.add(e(top(i,a),top(i,b)))
            F.add(e(bot(i,b),bot(P[j-1],colour(P[j-1],i))))
            F.add(spoke(i,a));F.add(spoke(i,b))
        assert F<=E and len(F)==4*len(P)
        return F
    C=[proper_triangle(P) for P in arcs]
    assert len(C)==n//3 and sum(map(len,arcs))==len(set(sum((list(x) for x in arcs),[])))
    allring=proper_triangle(list(range(n)))
    N=M^allring
    assert len(N)*2==len(V) and {v for x in N for v in x}==V
    T={spoke(i,0) for i in double}|{spoke(i,a) for i,a in one.items()}
    def expand(x,P,mid,ends):
        if x in P:
            P.remove(x);P.update(ends)
        else:P.add(mid)
    for i in double:
        x=e(top(i,1),top(i,2))
        a=len(V);b=a+1;V.update([a,b])
        mid=e(a,b);ends=[e(x[0],a),e(x[1],b)]
        E.remove(x);E.add(mid);E.update(ends)
        expand(x,M,mid,ends);expand(x,N,mid,ends)
        T.add(mid)
        for cycle in C:
            if x in cycle:
                cycle.remove(x);cycle.update([mid]+ends)
    def pm(P):return P<=E and {v for a in P for v in a}==V and len(P)*2==len(V)
    assert pm(M) and pm(N) and T<=M
    assert len(T)==len(W) and len(T-N)==n-len(free) and len(T&N)==len(double)
    seen=set()
    for cycle in C:
        assert pm(M^cycle)
        X={v for a in cycle for v in a}
        assert X.isdisjoint(seen);seen.update(X)
        Y={min(X)}
        while True:
            Z=Y|{v for a in cycle if Y.intersection(a) for v in a}
            if Z==Y:break
            Y=Z
        assert X==Y
    # On the subdivided graph, verify forcing once more by unique-matching peeling.
    # Here T fixes the central edge, so the remaining top two vertices lack their
    # only mutual edge. Pick a degree-one vertex and verify its mate.
    R=V-{v for z in T for v in z}
    while True:
        deg={v:[] for v in R}
        for a,b in E:
            if a in R and b in R:deg[a].append(b);deg[b].append(a)
        a=next((v for v in R if len(deg[v])==1),None)
        if a is None:break
        b=deg[a][0];assert e(a,b) in M;R-= {a,b}
    assert list(pairings(E,R))==[{z for z in M if set(z)<=R}]
    assert solve(n,2*n-len(T)+1) is None
    print('n,vertices,edges,tau,b,loss,nu',n,len(V),len(E),len(T),len(T-N),len(T&N),len(C))
if __name__=='__main__':
    prism()
    example(19,{0,12,15},{8:1,10:2,3:2},[(3*i,3*i+1,3*i+2) for i in range(6)])
    example(23,{0,17,11,5},{7:0},[(0,1,5),(2,3,7),(4,6,9),(8,10,13),(11,12,16),(14,15,19),(17,18,22)])

