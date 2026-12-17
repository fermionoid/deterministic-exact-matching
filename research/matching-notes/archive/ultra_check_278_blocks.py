"""Review 278. Check the four-block coefficient using endpoint matchings,
and check Schur reduction in finite examples with parallel physical edges.
Run with python3.11 -B ultra_check_278_blocks.py.
"""
from itertools import product
from random import Random


def pf(A, support=None):
    ids = tuple(range(len(A))) if support is None else tuple(support)
    if not ids:
        return 1
    a = ids[0]
    return sum((-1)**(j+1)*A[a][b]*pf(A, ids[1:j]+ids[j+1:])
               for j,b in enumerate(ids) if j and A[a][b])


def polarized(Z,W):
    return Z[0]*W[3]+Z[3]*W[0]-Z[1]*W[2]-Z[2]*W[1]


def sandwich(U,P):
    return tuple(U[2*i]*P[2*j+1]-U[2*i+1]*P[2*j] for i,j in product(range(2),repeat=2))


def mixed(E):
    # Inclusion-exclusion with independent block switches.
    sm = 0
    for bits in product(range(2),repeat=4):
        A = [[0]*8 for _ in range(8)]
        for index, block in enumerate(E):
            row,col = 2*(index%2), 4+2*(index//2)
            if bits[index]:
                for i,j in product(range(2),repeat=2):
                    A[row+i][col+j] = block[2*i+j]
                    A[col+j][row+i] = -block[2*i+j]
        sm += (-1)**sum(bits)*pf(A)
    return sm


def coeffs():
    units = [tuple(int(j==i) for j in range(4)) for i in range(4)]
    n = 0
    for U,P,V,Q in product(units,repeat=4):
        x = mixed((U,P,V,Q))
        assert x == -polarized(sandwich(U,P),sandwich(V,Q))
        n += bool(x)
    assert n == 16
    print("integer mixed coefficients", 4**4, "nonzero", n)


def pm_weights(edges):
    # Each position is a consecutive pair. All original matching edges
    # are absent. Full positions absent from a subset get the baseline edge.
    def rec(V):
        if not V:
            yield 0
            return
        u = min(V)
        for i,j,w,x in edges:
            if i == u and j in V:
                for r in rec(V-{i,j}):
                    yield r+w
    return rec


def check_schur(seed,q,p,omega):
    rng=Random(seed)
    assert pow(omega,q,p)==1 and all(pow(omega,i,p)!=1 for i in range(1,q))
    sizes=[2,4,6]
    seen=[0]*3
    for trial in range(1000):
        m=4
        edges=[]
        for i in range(2*m):
            for j in range(i+1,2*m):
                for _ in range(rng.choice([0]*7+[1]*2+[2])):
                    edges.append((i,j,rng.randrange(q),rng.randrange(1,p)))
        if len({(i,j) for i,j,_,_ in edges})==len(edges):
            continue
        rec=pm_weights(edges)
        subs=[[a for a in range(2*m) if mask>>(a//2)&1] for mask in range(1<<m)]
        ww=[list(rec(set(v))) for v in subs]
        if any(w%q==0 for row in ww[1:] for w in row):
            continue
        # choose maximal number of baseline pairs with no alternate matching
        h=max((mask for mask in range(1<<m) if not any(ww[z] for z in range(1,1<<m) if z&mask==z)),key=int.bit_count)
        U=subs[h]
        if len(U) not in sizes:
            continue
        rem=[mask for mask in range(1<<m) if not mask&h]
        sums=[0]*len(rem)
        for a in range(q):
            A=[[0]*8 for _ in range(8)]
            for i,j,w,x in edges+[(i,i+1,0,1) for i in U[::2]]:
                A[i][j]=(A[i][j]+pow(omega,a*w,p)*x)%p
                A[j][i]=-A[i][j]
            assert pf(A,U)%p==1
            W=[r[:] for r in A]
            live=set(range(8))
            for i in U[::2]:
                j=i+1
                inv=pow(W[i][j],-1,p)
                live-={i,j}
                for u in live:
                    for v in live:
                        W[u][v]=(W[u][v]+(W[u][i]*W[j][v]-W[u][j]*W[i][v])*inv)%p
            for l,mask in enumerate(rem):
                v=pf(W,subs[mask])%p
                assert v==pf(A,subs[h|mask])%p
                sums[l]=(sums[l]+v)%p
        assert sums==[q]+[0]*(len(sums)-1)
        seen[sizes.index(len(U))]+=1
    print("Schur q, characteristic, instances", q,p,seen)
    assert sum(seen)


if __name__=="__main__":
    coeffs()
    for q,p,w in [(2,3,2),(3,7,2),(4,5,2),(6,7,3)]:
        check_schur(278+q,q,p,w)

