"""Exact small Pfaffian sums, a permutation family, and the 12-edge exclusion.
No inputs, external packages or other project imports. Python 3.
"""
from collections import Counter
from itertools import combinations,product
from math import factorial

def matchings(V,E):
    if not V:
        yield ()
        return
    u=V[0]
    for i in range(1,len(V)):
        e=(u,V[i])
        if e in E:
            for R in matchings(V[1:i]+V[i+1:],E):
                yield (e,)+R

def signed_rows(N,L,R,r):
    V=tuple(range(2*N))
    assert R<=set(L) and all(0<=u<v<2*N for u,v in L)
    assert min(L.values())>0 and len(set(L.values()))==len(L)
    for M in matchings(V,L):
        if sum(e in R for e in M)!=r:continue
        x=sum(i<k<j<l for (i,j),(k,l) in combinations(M,2))
        perm=sum(M,())
        assert x%2==sum(a>b for a,b in combinations(perm,2))%2
        yield (-1)**x,tuple(L[e] for e in M)

def moments(rows,j):
    H=Counter()
    for s,row in rows:
        for a in product(row,repeat=j): H[sum(a)]+=s
    return {e:z for e,z in sorted(H.items()) if z}

def six():
    L={(0,1):7,(0,2):5,(0,3):8,(0,4):2,(0,5):11,
       (1,2):6,(1,3):9,(1,4):3,(1,5):12,
       (2,4):1,(2,5):10,(3,4):4,(3,5):13}
    R={(0,2),(0,3),(1,2),(1,3)}
    assert sorted(L.values())==list(range(1,14))
    rows=list(signed_rows(3,L,R,1))
    assert len(rows)==8
    print("13 edges",rows)
    for j in range(5):
        H=moments(rows,j)
        print(j,H)
        if j<4:assert not H
        else:assert H[11]==4
    del L[0,1]
    assert list(signed_rows(3,L,set(),0))==rows
    assert set().union(*(set(p) for s,p in rows))==set(L.values())

def family(k):
    p=2*k
    N=p+1
    V=range(2*N)
    m=N*(2*N-1)
    L0=(m+1)//2
    def both(Q):
        return [a for x in Q for a in (-x,x)]
    if k==1:
        t=both([1,3,4])
    else:
        t=both(range(1,k+1))+both(3*k+3+j*(2*k+3) for j in range(k))+both([k+1])
    group=[0]*p+[1]*p+[2]*2
    R={(u,v) for u in range(p) for v in range(p,2*p)}
    L={(u,v):L0+t[u]+t[v] for u,v in combinations(V,2) if group[u]!=group[v]}
    remaining=iter(sorted(set(range(1,m+1))-set(L.values())))
    for e in combinations(V,2):
        if e not in L:L[e]=next(remaining)
    assert sorted(L.values())==list(range(1,m+1))
    return N,L,R,p-1

def verify_family(k):
    N,L,R,r=family(k)
    rows=list(signed_rows(N,L,R,r))
    assert len(rows)==2*(N-1)**2*factorial(N-2)
    d=N*(N-1)//2
    # Each positive/negative coefficient at j<=d+1 is strictly less than
    # base=2**bits. Direct integer evaluation is injective on each side.
    bits=(len(rows)*N**(d+1)).bit_length()+1
    totals=[0]*(d+2)
    for s,row in rows:
        Q=s
        shifts=[bits*a for a in row]
        for j in range(d+2):
            totals[j]+=Q
            if j<=d:Q=sum(Q<<a for a in shifts)
    assert not any(totals[:-1]) and totals[-1]!=0
    if k==1:assert moments(rows,4)[13]==4
    print("complete N,m,r,count,first",N,len(L),r,len(rows),d+1,flush=True)

def exclude12():
    # Cells are intersections of positive rows and negative columns.
    # Conjugate row/column indices to put label 1 at (0,1).
    cells=[(i,j) for i in range(4) for j in range(4) if i!=j]
    rel=[[int(i==p)-int(j==q) for p,q in cells] for i,j in cells]
    hits=Counter()
    def visit(A,left):
        n=len(A)
        if n==12:
            hits['prefix']+=1
            T=[]
            for d,s in [(0,1),(1,-1)]:
                for r in range(4):
                    T.append((s,tuple(m+1 for m,k in enumerate(A) if cells[k][d]==r)))
            if moments(T,2):return
            hits['second']+=1
            if not moments(T,3):hits['third']+=1
            return
        for x in sorted(left):
            B=A+[x]
            # Test degree n+2 using all unordered pairs of distinct labels.
            # An unused label would be at least n+2, so it cannot affect it.
            if sum(rel[B[i]][B[n-i]] for i in range(n+1) if i<n-i):continue
            visit(B,left-{x})
    visit([0],set(range(1,12)))
    assert (hits['prefix'],hits['second'],hits['third'])==(1008,36,0)
    print("12 active consecutive labels",hits['prefix'],hits['second'],hits['third'])

if __name__=="__main__":
    six()
    exclude12()
    for k in range(1,31):family(k)
    for k in (1,2,3):verify_family(k)

