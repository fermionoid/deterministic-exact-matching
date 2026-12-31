"""Physical-edge verification of the two complementary triangle families.

Each side uses the same integer index range; an edge is (left, right, red).
Default: verify both unsubdivided and simple graphs.  No project imports.
"""
from functools import lru_cache
from math import comb

def graph(a,b,c,subdivide=True):
    assert a>=1 and b>=1 and c in (0,1)
    n=a+b
    E=[(i,j,1) for i in range(a) for j in range(i,a)]
    E.extend((i,j,1) for i in range(a,n) for j in range(a,i+1))
    for i in range(n):
        if subdivide and i<a-1:
            z=n+i
            E.extend([(i,z,0),(z,z,0),(z,i+1,0)])
        else:E.append((i,(i+1)%n,c*int(i==a-1)))
    m=n+(a-1 if subdivide else 0)
    assert len(set(E))==len(E)
    if subdivide:assert len({(i,j) for i,j,_ in E})==len(E)
    return m,E

def induced(E):
    # An induced matching is a collection of edges with no cross adjacency.
    # Test for a triple by intersections of compatibility sets.
    R={(i,j) for i,j,c in E if c}
    C=sorted(R)
    nbr=[sum(1<<l for l,(x,y) in enumerate(C)
             if (x,j) not in R and (i,y) not in R) for i,j in C]
    assert any(nbr)
    for i,mask in enumerate(nbr):
        while mask:
            k=(mask&-mask).bit_length()-1
            assert not nbr[k]&nbr[i]
            mask&=mask-1

def count_pm(m,E):
    # Explicitly keeps both colors of parallel pairs. Summary by red count:
    # number of PMs, bitwise union of their edge IDs.
    row=[[] for _ in range(m)]
    col=[[] for _ in range(m)]
    neighbors=[set() for _ in range(2*m)]
    for h,(i,j,c) in enumerate(E):
        row[i].append((i,j,c,h));col[j].append((i,j,c,h))
        neighbors[i].add(m+j);neighbors[m+j].add(i)
    seen={0};Q=[0]
    for x in Q:
        for v in neighbors[x]-seen:seen.add(v);Q.append(v)
    assert len(seen)==2*m
    @lru_cache(None)
    def visit(L,R):
        if not L:return {0:(1,0)}
        # Minimum physical degree among currently unmatched vertices.
        options=None
        for k in range(m):
            if (L>>k)&1:
                a=[e for e in row[k] if R>>e[1]&1]
                if not a:return {}
                if options is None or len(options)>len(a):options=a
            if (R>>k)&1:
                a=[e for e in col[k] if L>>e[0]&1]
                if not a:return {}
                if options is None or len(options)>len(a):options=a
            if len(options or [])==1:break
        out={}
        for i,j,c,h in options:
            for d,(q,v) in visit(L^(1<<i),R^(1<<j)).items():
                size,used=out.get(d+c,(0,0))
                out[d+c]=(size+q,used|v|(1<<h))
        return out
    F=visit((1<<m)-1,(1<<m)-1)
    used=0
    for _,v in F.values():used|=v
    assert used==(1<<len(E))-1
    return F

def verify(a,b,c,subdivide):
    m,E=graph(a,b,c,subdivide)
    induced(E)
    S=count_pm(m,E)
    assert set(S)==set(range(c,a+c))|set(range(a+1,a+b+1))
    # Low part: among a-1 positions, nonblue stretches can be split into
    # consecutive red runs. Cross-check the independent physical enumeration.
    for q in range(a):
        if q==0:ways=1
        else:ways=sum(comb(q-1,j-1)*comb(a-q,j)*(1<<(q-j)) for j in range(1,q+1))
        assert S[c+q][0]==ways
    for j in range(1,b+1):assert S[a+j][0]==comb(b-1,j-1)
    if not c:
        assert 0 in S and a not in S and a+b in S
    return {q:S[q][0] for q in sorted(S)}

def distance_graph(a,subdivide):
    # A: red diagonal and upper steps, B: red downward and one-step forward.
    # A's superdiagonal is red only in the subdivided version.
    b=a+2;n=a+b
    E=[(i,j,1) for i in range(a) for j in range(i,a)
       if subdivide or j!=i+1]
    E.extend((i,j,1) for i in range(a,n) for j in range(a,min(i+2,n)) if j!=i)
    E.extend((i,i,0) for i in range(a,n))
    E.extend([(a-1,a,0),(n-1,0,0)])
    for i in range(a-1):
        if subdivide:
            E.extend([(i,n+i,0),(n+i,n+i,0),(n+i,i+1,0)])
        else:E.append((i,i+1,0))
    m=n+(a-1 if subdivide else 0)
    assert len(E)==len(set((i,j) for i,j,_ in E))
    return m,E

def distance(a,subdivide):
    m,E=distance_graph(a,subdivide)
    H=0
    for part in (0,1):
        edges=[(i,j,c) for i,j,c in E if c and int(i>=a)==part]
        assert all(int(j>=a)==part for i,j,c in edges)
        if part or not subdivide:
            induced(edges)
            H+=2
        else:
            ordered=sorted({i for i,j,c in edges})
            rows=[{j for i,j,c in edges if i==x} for x in ordered]
            assert all(x>=y for x,y in zip(rows,rows[1:]))
            H+=1
    S=count_pm(m,E)
    assert min(S)==a and S[a][0]==S[a+1][0]==1
    A,B=S[a][1],S[a+1][1]
    assert {e[:2] for j,e in enumerate(E) if e[2] and A>>j&1}=={(i,i) for i in range(a)}
    assert {e[:2] for j,e in enumerate(E) if e[2] and B>>j&1}=={(i,i+1) for i in range(a,2*a+1)}
    d=sum(bool((A^B)>>j&1) for j,(_,_,red) in enumerate(E) if red)
    assert d==2*a+1
    if not subdivide:assert m==2*(a+1)
    return H,d

if __name__=='__main__':
    for D in range(1,15):
        A=verify(D,D,0,False)
        B=verify(D,D,0,True)
        assert A==B
        if D<=4:print('modulus',D,B)
        if D>=2:print('length',D,'(h, distance)',distance(D,False),distance(D,True))
    # Failed shortcut to a distance example. Even the switched low layer
    # can agree with the opposite high layer on all middle diagonals.
    for k in range(3,15):
        S=verify(k,3,1,True)
        assert S[k]==2**(k-2)
    print('all tests passed')
