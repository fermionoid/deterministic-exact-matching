"""Brute-force PM checks for complete and incomplete corners, signed baseline, and recognition."""
from ultra_check_07_core import tr
from itertools import combinations,product
from random import Random
from collections import Counter
from math import comb


def pm(n,E):
    adj=[[] for _ in range(n)]
    for j,(a,b,c) in enumerate(E):
        adj[a].append((b,j))
        adj[b].append((a,j))
    def go(vertices):
        if not vertices:
            yield ()
            return
        a=min(vertices)
        for b,j in adj[a]:
            if b in vertices:
                for tail in go(vertices-{a,b}):
                    yield (j,)+tail
    return list(go(set(range(n))))


def make(n,edges,red,base):
    m=len(edges)
    A=[(2*j,2*j+1,(base>>j)&1) for j in range(m)]
    ports=[[] for i in range(n)]
    for j,(u,v) in enumerate(edges):
        ports[u].append(2*j)
        ports[v].append(2*j+1)
    for a,ends in enumerate(ports):
        for u,v in combinations(ends,2):
            A.append((u,v,int(a in red)))
    return A


def color(E,M):
    return sum(E[j][2] for j in M)


def removed(m,M):
    return ((1<<m)-1)^sum(1<<j for j in M if j<m)


def check_output(n,E,m):
    actual=pm(n,E)
    r=min((color(E,M) for M in actual if color(E,M)%2),default=None)
    status,value=tr.expansion(n,E,range(m))
    if status=='yes':
        assert value[0]==r and any(sorted(M)==value[1] for M in actual)
    elif status=='no':
        assert r is None
    else:
        assert status=='lower' and (r is None or value<=r)
    return status,value,r


def full(n,edges,red,base):
    m=len(edges)
    A=make(n,edges,red,0)
    actual=pm(2*m,A)
    best=min(((color(A,M),removed(m,M)) for M in actual if color(A,M)%2),default=None)
    assert tr.red_min(n,edges,red)==best,(edges,red,best)
    assert check_output(2*m,A,m)[0]!='lower'
    # Check red-endpoint residue formula through the second modulus bit (mod 4 red).
    for M in actual:
        x=removed(m,M)
        endpoints=sum(int(a in red)+int(b in red) for i,(a,b) in enumerate(edges) if (x>>i)&1)
        assert endpoints==2*color(A,M)
        low=sum((comb(endpoints,1<<j)%2)<<j for j in range(3))
        assert low==2*(color(A,M)%4)
    A=make(n,edges,red,base)
    w0=sum(e[2] for e in A[:m])
    costs=[int(a in red)+int(b in red)-2*((base>>i)&1) for i,(a,b) in enumerate(edges)]
    neg=sum(1<<i for i,c in enumerate(costs) if c<0)
    deg=[0]*n
    for i,(a,b) in enumerate(edges):
        if (neg>>i)&1:
            deg[a]+=1
            deg[b]+=1
    terminals=[i for i in range(n) if deg[i]%2]
    D=[(a,b,abs(c)) for (a,b),c in zip(edges,costs)]
    def test(w):
        y=sum(c%4 for i,c in enumerate(costs) if ((w^neg)>>i)&1)
        return comb(y,2)%2
    reply=tr.solve(n,D,terminals,2,test)
    # Compare to the realized PM family, including the lexicographic tiebreak after XOR.
    oracle=[]
    for M in actual:
        x=removed(m,M)
        val=color(A,M)
        assert 2*(val-w0)==sum(c for i,c in enumerate(costs) if (x>>i)&1)
        assert test(x^neg)==(val-w0)%2
        if (val-w0)%2:
            oracle.append((val,x^neg))
    if reply is None:
        assert not oracle
    else:
        offset=sum(-c for c in costs if c<0)
        assert (reply[0]-offset)%2==0
        assert (w0+(reply[0]-offset)//2,reply[1])==min(oracle)
    return len(actual),len(terminals)


def expansion_checks():
    rng=Random(7077)
    total=0
    cases=0
    hist=Counter()
    for m in range(4):
        for edges in product([(0,0),(0,1),(1,1)],repeat=m):
            for col in range(4):
                for base in range(1<<m):
                    length,t=full(2,edges,{j for j in range(2) if (col>>j)&1},base)
                    total+=length
                    cases+=1
                    hist[t]+=1
    status=Counter()
    for i in range(650):
        n=rng.randrange(1,6)
        m=rng.randrange(1,7)
        edges=[(rng.randrange(n),rng.randrange(n)) for _ in range(m)]
        red={i for i in range(n) if rng.randrange(2)}
        length,t=full(n,edges,red,rng.randrange(1<<m))
        total+=length
        cases+=1
        hist[t]+=1
        a=make(n,edges,red,0)
        sparse=a[:m]+[e for e in a[m:] if rng.randrange(3)]
        out,val,r=check_output(2*m,sparse,m)
        status[out if out!='lower' else ('lower', 'no' if r is None else 'equal' if val==r else 'strict')]+=1
    print('complete checks: inputs,all PMs,negative boundary sizes',cases,total,dict(hist))
    print('incomplete permitted',dict(status))
    X=[(0,1,0),(2,3,0),(4,5,0)]
    for red in [[(1,2),(3,4),(5,0),(0,2)],[(0,2),(0,3),(0,4),(0,5),(1,2)]]:
        E=X+[(u,v,1) for u,v in red]
        print('incomplete example',E,check_output(6,E,3),'actual cost spectrum',sorted(color(E,M) for M in pm(6,E)))


def recognition(n):
    # Enumerate uncoloured graphs via the list of all actual perfect matchings.
    # A necessary graph property is that every triangle-free matching choice works
    # whenever some choice works, and its nontrivial cliques are invariant.
    allpairs=list(combinations(range(n),2))
    complete=[(*p,0) for p in allpairs]
    allpm=[set(P) for P in pm(n,complete)]
    count=Counter()
    for G in range(1<<len(allpairs)):
        edges={i for i in range(len(allpairs)) if (G>>i)&1}
        options=[M for M in allpm if M<=edges]
        if not options:
            continue
        adj=[set() for _ in range(n)]
        for i in edges:
            u,v=allpairs[i]
            adj[u].add(v)
            adj[v].add(u)
        triangles={i for i in edges if adj[allpairs[i][0]] & adj[allpairs[i][1]]}
        choices=[M for M in options if not M&triangles]
        def clique_union(M):
            a=[{u} for u in range(n)]
            for i in edges-M:
                u,v=allpairs[i]
                a[u].add(v)
                a[v].add(u)
            return all(a[u]==a[v] for u in range(n) for v in a[u])
        true=[M for M in options if clique_union(M)]
        if true:
            assert choices==true
            for v in range(n):
                if len(adj[v])>=3:
                    assert sum(i not in triangles and v in allpairs[i] for i in edges)==1
            count['representable']+=1
            count['multiple']+=int(len(true)>1)
        count['has PM']+=1
    print('simple recognition',n,1<<len(allpairs),dict(count))


if __name__=='__main__':
    expansion_checks()
    recognition(4)
    recognition(6)
