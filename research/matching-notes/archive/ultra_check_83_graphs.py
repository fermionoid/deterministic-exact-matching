"""Direct all-blue matching enumeration and degree-kernel stress tests."""
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from fractions import Fraction as F
from random import Random


def true_differences(h):
    # Expand all private odd paths as actual graph edges, vertices numbered
    # consecutively. Branch on smallest available degree on either shore.
    edge=[]
    n=8*h
    def v(i,c,right=False):
        return 8*(i%h)+2*"xaby".index(c)+right
    def path(a,b,k):
        nonlocal n
        for i in range(k):
            c=b if i==k-1 else n
            n+=int(i!=k-1)
            edge.append((a,c))
            a=c
    for i in range(h):
        for c in "xab":
            path(v(i,c),v(i,c,True),1)
        for c in "ab":
            path(v(i,"x"),v(i,c,True),1)
            path(v(i,c),v(i+1,"x",True),1)
            path(v(i,"y"),v(i,c,True),4*h+1)
            path(v(i,c),v(i,"y",True),4*h+1)
    assert len({tuple(sorted(e)) for e in edge})==len(edge)
    neighbors=[0]*n
    ids={}
    for j,(a,b) in enumerate(edge):
        neighbors[a]|=1<<b
        neighbors[b]|=1<<a
        ids[a,b]=ids[b,a]=1<<j
    def enumerate_pm(left,mask):
        while left:
            possible=left
            best=10
            while possible:
                bit=possible&-possible
                possible-=bit
                a=bit.bit_length()-1
                A=neighbors[a]&left
                if A.bit_count()<best:
                    best=A.bit_count()
                    pivot,choices=a,A
                    if best<=1:break
            if not choices:return
            left^=1<<pivot
            if best==1:
                left-=choices
                mask|=ids[pivot,choices.bit_length()-1]
            else:
                while choices:
                    bit=choices&-choices
                    choices-=bit
                    yield from enumerate_pm(left-bit,mask|ids[pivot,bit.bit_length()-1])
                return
        yield mask
    sols=list(enumerate_pm((1<<n)-1,0))
    assert len(sols)==len(set(sols))==4**h+2**h
    d=min((a^b).bit_count() for a,b in combinations(sols,2))
    shortest=[(a&~b,b&~a) for a in sols for b in sols if (a^b).bit_count()==d]
    maxN=max(sum(0<(a^b).bit_count()<2*d for b in sols) for a in sols)
    assert d==4*h and len(shortest)==len(set(shortest))==2**(h+1)
    assert n+len(edge)==32*h*h+19*h and maxN==1
    print("true h,V,E,PM,d,directions,max-neighbors",h,n,len(edge),len(sols),d,len(shortest),maxN)


def degree(n,E,x):
    d=[0]*n
    for (i,j),a in zip(E,x):
        d[i]+=a
        d[j]+=a
    return tuple(d)


def coordinates(n,B):
    # Solve all fundamental systems at once via rational row operations
    # on [B | I]. Include loops with degree two, even though PM ignores them.
    r=len(B)
    A=[[F((u==i)+(v==i)) for u,v in B]+[F(int(i==j)) for j in range(n)]
       for i in range(n)]
    for j in range(r):
        t=next((i for i in range(j,n) if A[i][j]),None)
        if t is None:return None
        A[t],A[j]=A[j],A[t]
        q=A[j][j]
        A[j]=[a/q for a in A[j]]
        for i in range(n):
            if i!=j and A[i][j]:
                c=A[i][j]
                A[i]=[a-c*b for a,b in zip(A[i],A[j])]
    return [row[r:] for row in A]


def basis_tests():
    stats=Counter()
    values=set()
    for n in range(1,6):
        columns=list(combinations_with_replacement(range(n),2))
        for k in range(1,n+1):
            for B in combinations(columns,k):
                inv=coordinates(n,B)
                if inv is None:continue
                stats["bases"]+=1
                for u,v in columns:
                    if (u,v) in B:continue
                    x=[row[u]+row[v] for row in inv]
                    if any(x[k:]):continue
                    stats["in-span"]+=1
                    values.update(x[:k])
                    assert degree(n,B+((u,v),),x[:k]+[-1])==(0,)*n
    A=coordinates(6,((0,1),(1,2),(2,0),(3,4),(4,5),(5,3)))
    assert all(abs(row[2]+row[3])==F(1,2) for row in A)
    assert values=={F(i,2) for i in (-4,-2,-1,0,1,2,4)},values
    print("fundamental",dict(stats),sorted(map(str,values)))


def signed_pieces(n,E,x,rng):
    # Distinguish the two incidences even for a loop or a repeated edge.
    copy=[]
    pool=[{1:[],-1:[]} for _ in range(n)]
    for edge,(a,b) in enumerate(E):
        sign=1 if x[edge]>0 else -1
        for _ in range(abs(x[edge])):
            c=len(copy)
            copy.append((edge,sign))
            pool[a][sign].append(2*c)
            pool[b][sign].append(2*c+1)
    mate={}
    for slot in pool:
        assert len(slot[1])==len(slot[-1])
        rng.shuffle(slot[1])
        for a,b in zip(slot[1],slot[-1]):mate[a]=b;mate[b]=a
    unused=set(range(len(copy)))
    while unused:
        start=2*min(unused)
        c=start
        trail=[]
        while True:
            unused.remove(c//2)
            trail.append(copy[c//2])
            c=mate[c^1]
            if c==start:break
        assert len(trail)%2==0
        assert all(trail[i][1]==-trail[i-1][1] for i in range(len(trail)))
        yield trail


def pack(trails,s):
    pending=[]
    for trail in trails:
        if len(trail)>s:
            for j in range(0,len(trail),s):yield trail[j:j+s]
        else:
            if len(trail)+len(pending)>s:
                yield pending
                pending=[]
            pending.extend(trail)
    if pending:yield pending


def norm(x):
    return sum(map(abs,x))


def labels(W,x):
    return tuple(sum(a*b for a,b in zip(row,x)) for row in W)


def stress(n,E,basis,W,limit):
    # Cases have disjoint supports with primitive 1D degree kernel on
    # each component. Enumerate all integral parameters through the specified
    # box, then verify that every excluded vector is too long.
    d=len(E)
    assert all(degree(n,E,z)==(0,)*n and 1 in map(abs,z) for z in basis)
    lengths={tuple(z):norm(z) for z in basis}
    assert all(sum(int(z[i]!=0) for z in basis)==1 for i in range(d))
    vectors=[]
    for c in product(range(-limit,limit+1),repeat=len(basis)):
        if not any(c):continue
        x=tuple(sum(a*z[i] for a,z in zip(c,basis)) for i in range(d))
        if not any(labels(W,x)):vectors.append(x)
    lam=min(map(norm,vectors))
    assert lam>=16 and (limit+1)*min(lengths.values())>=2*lam
    near=[x for x in vectors if norm(x)<2*lam]
    s=(lam-1)//2
    lookup={}
    rng=Random(8302)
    top=0
    repeats=0
    for x in near:
        for _ in range(10):
            pieces=list(pack(signed_pieces(n,E,x,rng),s))
            top=max(top,len(pieces))
            total=[0]*d
            for trail in pieces:
                z=[0]*d
                for i,sign in trail:
                    z[i]+=sign
                    total[i]+=sign
                assert norm(z)==len(trail)<=s
                record=degree(n,E,z),labels(W,z)
                assert norm(record[0])<=2
                if record in lookup:repeats+=1
                assert lookup.setdefault(record,z)==z
            assert tuple(total)==x
    assert top<=12
    print("K n,edges,labels,lambda,near,groups,records,repeats",
          n,d,len(W),lam,len(near),top,len(lookup),repeats)


def stress_tests():
    # Two odd triangles and a bridge. The bridge has signed multiplicity -2.
    hand=[(0,1),(1,2),(2,0),(0,3),(3,4),(4,5),(5,3)]
    h=[1,-1,1,-2,1,-1,1]
    stress(12,hand+[(a+6,b+6) for a,b in hand],
           [h+[0]*7,[0]*7+h],[[2]+[0]*6+[3]+[0]*6],10)
    # A loop is an odd closed walk of length one, with two incidences.
    stress(4,[(0,0),(0,1),(1,1),(2,2),(2,3),(3,3)],
           [[1,-2,1,0,0,0],[0,0,0,1,-2,1]],[[3,0,0,4,0,0]],14)
    for weights in [((5,7,11),),((1,2,0),(0,-2,3))]:
        E=[(4*j+i,4*j+(i+1)%4) for j in range(3) for i in range(4)]
        W=[[z for t in row for z in (t,0,0,0)] for row in weights]
        basis=[[0]*(4*j)+[1,-1,1,-1]+[0]*(8-4*j) for j in range(3)]
        stress(12,E,basis,W,24)


if __name__=="__main__":
    for h in range(2,6):true_differences(h)
    basis_tests()
    stress_tests()

