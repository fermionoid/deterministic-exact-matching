"""Small exact checks for anchored_switch.py."""
from anchored_switch import Network,F
from itertools import combinations
from random import Random

def corank(M,I):
    I=list(I)
    n=len(I)
    A=[[F(M[i][j]) for j in I] for i in I]
    t=0
    for j in range(n):
        l=next((l for l in range(t,n) if A[l][j]),None)
        if l is None:
            continue
        A[t],A[l]=A[l],A[t]
        for k in range(t+1,n):
            if not A[k][j]:
                continue
            a=A[k][j]/A[t][j]
            for v in range(j,n):
                A[k][v]-=a*A[t][v]
        t+=1
    return n-t

def singular(net,I):
    # Walk around each physical circle, alternate two signed products.
    W,Z=net.wires(I)
    seen=set()
    count=0
    for i in range(net.N):
        if i in seen:
            continue
        j=i
        a=b=F(1)
        while j not in seen:
            seen.add(j)
            j,z=W[j]
            a*=z
            seen.add(j)
            j,z=Z[j]
            b*=z
        assert j==i
        count+=int(a==b)
    assert count<=1
    return count

def check(N,E,r,side=None,samples=None):
    net=Network(N,E,r,side)
    H=net.matrix()
    assert all(H[i][j]==-H[j][i] for i in range(len(H)) for j in range(i+1))
    G=net.matrix(True) if side else None
    solutions={X for X in combinations(range(len(E)),N//2) if sum(E[i][2] for i in X)==r
               and sorted(v for i in X for v in E[i][:2])==list(range(N))}
    d=len(net.moves)+1
    ranges=range(1<<d) if samples is None else [rng.randrange(1<<d) for _ in range(samples)]
    found=set()
    hits=0
    for mask in ranges:
        I={i for i in range(d) if mask>>i&1}
        fail=singular(net,I)
        assert 2*fail==corank(H,[2*i+j for i in I for j in (0,1)])
        if G is not None:
            assert fail==corank(G,I)
        if fail:
            found.add(tuple(net.recover(I)))
            hits+=1
    assert found<=solutions and (samples is not None or found==solutions)
    for X in sorted(solutions):
        I=net.witness(X)
        assert singular(net,I)==1 and X==tuple(net.recover(I))
        assert corank(H,[2*i+j for i in I for j in (0,1)])==2
        if G is not None:
            assert corank(G,I)==1
    return len(ranges),hits,len(solutions)

if __name__=='__main__':
    rng=Random(78942)
    cases=[(2,[(0,1,1)]),(2,[(0,1,1),(1,0,0),(1,0,1)]),
           (4,[(1,0,0),(2,3,0)]),(4,[(0,1,1),(1,2,0),(2,3,0),(3,0,1)])]
    for N,E in cases:
        for side in ([i%2 for i in range(N)],None):
            print(N,len(E),bool(side),[check(N,E,r,side) for r in range(N//2+1)],flush=True)
    E=[(i,j,(j-i)%2) for i,j in combinations(range(4),2)]
    print('K4', [check(4,E,r,None,105) for r in range(3)],flush=True)
    for n in [3,4,5]:
        E=[(2*i,2*i+1,rng.randrange(2)) for i in range(n)]
        for j in range(n):
            u,v=rng.sample(range(2*n),2)
            E.append((u,v,j%2))
        print('general',n,check(2*n,E,sum(e[2] for e in E[:n]),None,20),flush=True)
        E=[(i,n+j,int(i==j)) for i in range(n) for j in range(n) if i==j or (i+j)%2]
        print('bipartite',n,check(2*n,E,n-2,[0]*n+[1]*n,20),flush=True)
