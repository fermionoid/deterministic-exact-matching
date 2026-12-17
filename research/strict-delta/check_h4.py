"""Run with Python 3. Enumerate the two TU examples and all residue-only queries."""
from itertools import product, combinations, combinations_with_replacement
from collections import Counter
W=((0,3,2,4),(3,None,2,0),(4,0,None,0),(0,0,0,None))
G=set(range(5))
def layer(i,j,t):
    degree=[1]*4
    degree[i]=t
    degree[j]=2-t
    return {r:sum(W[a][b] for b,a in enumerate(r))%5
            for r in product(range(4), repeat=4)
            if all(r.count(k)==degree[k] for k in range(4))
            and all(W[a][b] is not None for b,a in enumerate(r))}
def triple_check():
    m=layer(0,1,1)
    seen={}
    for triple in combinations_with_replacement(m,3):
        key=tuple(tuple(sorted(c)) for c in zip(*triple))
        val=sum(m[r] for r in triple)
        if key in seen and seen[key][0]!=val:
            print('nonaffine relation:',seen[key],(val,triple))
            return
        seen[key]=val,triple
    raise AssertionError
triple_check()
B=[{0},{0,1},{1}]
patterns=[]
for i,j in [(0,1),(1,2)]:
    L=[layer(i,j,t) for t in range(3)]
    A=[set(m.values()) for m in L]
    patterns.append(A)
    witnesses=[(t,r,s) for t,m in enumerate(L) for r,v in m.items()
               for s in B[t] if (v+s)%5==4]
    print((i,j),[Counter(m.values()) for m in L],witnesses)
    assert bool(witnesses)==(i==0)
yes,no=patterns
assert no==[G-{4},{0,1,2},G-{3}]
assert yes==[G-{4},{0,1,2},G]
count=0
for t in range(3):
    for k in range(2,6):
        for R in combinations(G,k):
            assert (not yes[t].isdisjoint(R))==(not no[t].isdisjoint(R))
            count+=1
print(count,'identical answers')
for slope,offset in product(G,repeat=2):
    if offset==4 and (offset+2*slope)%5==3:
        assert (offset+slope)%5 in no[1]
        print('forced false positive',offset,slope,(offset+slope)%5)

# Local algebra behind the compression. No sampling of TU matrices is involved.
sets=[set(c) for k in range(1,6) for c in combinations(G,k)]
def add(X,Y):
    return {(x+y)%5 for x in X for y in Y}
assert all(len(add(X,X))<=3 for X in sets if len(X)<=2)
assert all(len(add(X,Y))>=3 for X in sets for Y in sets if min(len(X),len(Y))>=2)
directions=[(1,0),(0,1),(1,-1)]
def spread(D):
    return [sum(max(0,a) for a in L)-sum(min(0,a) for a in L)
            for L in ([x for x,y in D],[y for x,y in D],[x+y for x,y in D])]
pairs=0
for u,v in combinations(directions,2):
    assert abs(u[0]*v[1]-u[1]*v[0])==1
    for sign in (1,-1):
        for p,q in product(range(1,5),repeat=2):
            D=[u]*p+[(sign*v[0],sign*v[1])]*q
            if max(spread(D))>4:continue
            pairs+=1
            assert p+q<=4
            for i,j in product(range(1,min(2,p)+1),range(1,min(2,q)+1)):
                if i==j==2:continue # ruled out at (1,1)
                assert i+j-1<=2
print(pairs,'oriented size cases checked up to overall sign')
