"""Round 94. One fixed row with arbitrarily many columns, nonmoving third mark."""
from itertools import combinations


def build(s):
    # Paired vertices are numbered 2e and 2e+1. Orient each path using
    # the first vertex of the next matched edge.
    r=2*s+2
    n=2*(r+2*s)
    Q=[]
    P=list(range(0,2*r,2))
    E={tuple(sorted((u,u^1))) for u in range(n)}
    def link(u,v):
        assert u!=v
        E.add(tuple(sorted((u,v))))
    def wire(seq):
        for u,v in zip(seq,seq[1:]):
            link(u^1,v)
    wire(P)
    for t in range(1,s+1):
        b=2*t-1
        x=2*r+4*(t-1)
        path=[x,2*b,2*(b+1),x+2]
        wire(path)
        Q.append(path)
        link(1,2*b+1)
    B=[]
    for j in range(1,s+1):
        b=2*j-1
        z={0,2*b,2*(b+1)+1}
        z.update(2*i+1 for i in range(b+2,r))
        for t in range(1,s+1):
            x=2*r+4*(t-1)
            z.update((x,x+3) if t==j else (x+1,x+2))
        B.append(z)
    return n,E,P,Q,B


def components(n,E,B):
    unseen=set(range(n))-B
    adj=[set() for _ in range(n)]
    for u,v in E:
        adj[u].add(v)
        adj[v].add(u)
    while unseen:
        group=[unseen.pop()]
        for u in group:
            for v in adj[u]&unseen:
                group.append(v)
                unseen.remove(v)
        yield set(group)


def audit(s):
    n,E,P,Q,B=build(s)
    rows=[{u//2 for u in row} for row in [P]+Q]
    for j,row in enumerate([P]+Q):
        assert len(rows[j])==len(row)
        ends={row[0]//2,row[-1]//2}
        assert all(i==j or not ends&other for i,other in enumerate(rows))
    marked=[]
    for j,z in enumerate(B):
        comps=list(components(n,E,z))
        assert {P[0],P[-1]^1,Q[j][0],Q[j][-1]^1} <= z
        assert len(comps)==len(z)-2 and all(len(C)%2 for C in comps)
        gates=[{v//2 for v in C if v^1 in z} for C in comps]
        assert sorted(map(len,gates))==[1]*(len(comps)-1)+[3]
        D=next(C for C,G in zip(comps,gates) if len(G)==3)
        G=next(G for G in gates if len(G)==3)
        assert G=={0,2*j+1,2*j+2}
        marked.append(G)
        assert G<=rows[0] and (G&rows[j+1])==G-{0}
        assert all(i==j or not (G&rows[i+1]) for i in range(s))
        # Every ordinary component is a singleton, hence cannot have a
        # neutral NN visit containing a matched edge.
        assert all(C==D or len(C)==1 for C in comps)
        for t in range(s):
            for e in (0,2*t+1,2*t+2):
                if e in G or 2*e in D or 2*e+1 in D:
                    continue
                # The only ordinary-block edge in a different cell is a
                # singleton's gate. No third column uses it.
                assert all(u in (t,j) or e not in rows[u+1] for u in range(s))
    assert set.intersection(*marked)=={0}
    print("columns, vertices, edges, common unused-by-column mark",s,n,len(E),{0})


if __name__=="__main__":
    for s in (2,3,10,103):
        audit(s)

