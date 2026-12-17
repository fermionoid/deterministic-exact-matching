"""Check real integer coefficients by direct Pfaffian recursion, without contraction."""
from itertools import combinations_with_replacement as cwr
from functools import lru_cache
from math import prod, factorial
from random import Random
from collections import Counter

rng=Random(293)
J=(0,1,-1,0)
I=(1,0,0,1)
def minus(A):
    return tuple(-x for x in A)
def tr(A):
    return A[0]+A[3]
def trans(A):
    a,b,c,d=A
    return a,c,b,d
def det(A):
    a,b,c,d=A
    return a*d-b*c
def adj(A):
    a,b,c,d=A
    return d,-b,-c,a
def mult(*matrices):
    a,b,c,d=I
    for e,f,g,h in matrices:
        a,b,c,d=a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h
    return a,b,c,d
def rand():
    return rng.randint(-3,3)
def mat():
    return tuple(rand() for _ in range(4))
def sl():
    a,b,c=rand(),rand(),rand()
    return mult((1,a,0,1),(1,0,b,1),(1,c,0,1))

def pf(n,terms,quota,remove=()):
    # Each term is oriented block (i,j,X,variable). A constant uses variable -1.
    order=list(range(n))
    rng.shuffle(order)
    pos={x:2*r for r,x in enumerate(order) if x not in remove}
    adjac=[[] for _ in range(2*n)]
    for i,j,X,v in terms:
        if i not in pos or j not in pos:
            continue
        for h,x in enumerate(X):
            if not x or (i==j and h!=1):
                continue
            u,w=pos[i]+h//2,pos[j]+h%2
            if u>w:
                u,w,x=w,u,-x
            adjac[u].append((w,v,x))
    @lru_cache(None)
    def rec(mask,q):
        if sum(q)*2>mask.bit_count():
            return 0
        if mask==0:
            return 1
        i=(mask&-mask).bit_length()-1
        mask^=1<<i
        ans=0
        for j,v,x in adjac[i]:
            if not mask>>j&1 or (v>=0 and not q[v]):
                continue
            nq=q if v<0 else q[:v]+(q[v]-1,)+q[v+1:]
            sign=-1 if (mask&((1<<j)-1)).bit_count()&1 else 1
            ans+=sign*x*rec(mask^(1<<j),nq)
        return ans
    value=rec(sum(3<<p for p in pos.values()),tuple(quota))
    rec.cache_clear()
    return value

def cycles():
    z=0
    for m in range(3,8):
        for _ in range(60):
            blocks=[mat() for i in range(m)]
            U=mult(*(mult(X,J) for X in blocks))
            rev=mult(*(mult(minus(trans(X)),J) for X in reversed(blocks)))
            assert adj(U)==rev
            coeff=pf(m,[(i,(i+1)%m,X,i) for i,X in enumerate(blocks)],[1]*m)
            assert coeff==-tr(U)
            z+=1
    print('directed cycles',z)

def mixed():
    hits=Counter()
    for m in range(1,5):
        pairs=list(cwr(range(m),2))
        for d in range(m+1):
            for mon in cwr(pairs,d):
                powers=Counter(mon)
                if any(n>1+(i!=j) for (i,j),n in powers.items()):
                    continue
                D=[sl() for i in range(m)]
                W=[(i,j,mat() if i!=j else (0,rand(),0,0),-1) for i,j in pairs]
                orig=W+[(i,j,mult(D[i],J,trans(D[j])),v) for v,(i,j) in enumerate(powers)]
                expected=pf(m,orig,list(powers.values()))
                remove={i for i,j in mon if i==j}
                new=W.copy()
                n=m
                v=0
                for i,j in mon:
                    if i==j:
                        continue
                    if rng.randrange(2):
                        i,j=j,i
                    size=rng.randint(1,3)
                    path=[i]+list(range(n,n+size))+[j]
                    n+=size
                    steps=[sl() for _ in range(size)]
                    steps.append(mult(adj(mult(*steps)),minus(D[i]),adj(D[j])))
                    for (u,w),U in zip(zip(path,path[1:]),steps):
                        new.append((u,w,mult(U,minus(J)),v))
                        v+=1
                # Also allow unwanted terms incident to internal positions.
                if n<=7:
                    marked={tuple(sorted((i,j))) for i,j,_,t in new if t>=0}
                    for i,j in cwr(range(n),2):
                        if j>=m and (i,j) not in marked:
                            new.append((i,j,mat(),-1))
                actual=pf(n,new,[1]*v,remove)
                assert actual==expected*prod(factorial(t) for t in powers.values()),(m,mon,expected,actual)
                hits['total']+=1
                hits['nonzero']+=int(actual!=0)
                hits['doubled']+=int(2 in powers.values())
                hits['two doubled nonzero']+=int(list(powers.values()).count(2)==2 and actual!=0)
    print('mixed',dict(hits))
def singular():
    def U(i,j):
        X=(1,i,j,i*j)
        return mult(X if i<j else minus(X),J)
    A=mult(U(2,4),U(4,0),U(0,3))
    B=mult(U(2,5),U(5,1),U(1,3))
    assert any(A) and any(B) and det(A)==det(B)==0
    delta=det(tuple(a+b for a,b in zip(A,B)))
    assert delta%17
    print('singular steps',A,B,'det(sum)',delta)
if __name__=='__main__':
    cycles()
    mixed()
    singular()
