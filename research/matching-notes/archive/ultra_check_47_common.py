"""Common matching enumeration and exact lattice checks for round 47."""
from itertools import product, combinations
from functools import lru_cache
from random import Random
from collections import Counter

def indices(x):
    while x:
        yield (x&-x).bit_length()-1
        x&=x-1
def mask(S):return sum(1<<i for i in S)
def pms(n,E):
    adj=[[] for _ in range(n)]
    for j,(a,b) in enumerate(E):
        adj[a].append((b,j));adj[b].append((a,j))
    @lru_cache(None)
    def visit(U):
        if U==0:return (0,)
        x=next(indices(U))
        return tuple(t|(1<<j) for y,j in adj[x] if U>>y&1 for t in visit(U^(1<<x)^(1<<y)))
    return tuple(sorted(visit((1<<n)-1),key=lambda p:tuple(indices(p))))
def row(M,m):return [M>>j&1 for j in range(m)]
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def cut(E,S):return mask(j for j,(a,b) in enumerate(E) if (S>>a^S>>b)&1)
def lattice(V,target):
    # Work from last to first coordinate; the gcd pivot is the only row
    # kept with a nonzero in that column. Apply Bezout by Euclidean updates.
    V=[list(x) for x in V];b=list(target)
    for j in reversed(range(len(b))):
        cand=[x for x in V if x[j]]
        if not cand:
            if b[j]:return False
            continue
        V=[x for x in V if not x[j]]
        a=cand.pop()
        while cand:
            t=cand.pop()
            while t[j]:
                k=a[j]//t[j]
                a,t=t,[u-k*v for u,v in zip(a,t)]
            V.append(t)
        if b[j]%a[j]:return False
        k=b[j]//a[j]
        b=[u-k*v for u,v in zip(b,a)]
    return not any(b)

def bits(x):
    while x:
        yield (x&-x).bit_length()-1
        x&=x-1
def rank(rows):
    ps={}
    for x in rows:
        while x:
            u=x.bit_length()-1
            if u not in ps:
                ps[u]=x;break
            x^=ps[u]
    return ps

def functionals(d,P,constraints):
    # columns of all PM rows and all constraint vectors span the observable space.
    keep=sorted(rank(list(P)+[u for u,v in constraints]))
    R={}
    for u,v in constraints:
        while u:
            i=u.bit_length()-1
            if i not in R:R[i]=(u,v);break
            x,y=R[i];u^=x;v^=y
        if not u and v:return []
    out=[]
    for b in range(1<<(len(keep)-len(R))):
        x=0
        for i in keep:
            if i in R:
                z,v=R[i]
                bit=((z&x).bit_count()^v)&1
            else:
                bit=b&1;b>>=1
            x|=bit<<i
        assert all((u&x).bit_count()%2==v for u,v in constraints)
        out.append(x)
    return out

def pet():
    return sorted(tuple(sorted(e)) for e in [(i,(i+1)%5) for i in range(5)]+[(5+i,5+(i+2)%5) for i in range(5)]+[(i,i+5) for i in range(5)])
def decomposition(P,left,double,rows,target):
    # left denotes support, double denotes coordinates still needed twice.
    P=tuple(p for p in P if not (p&~left))
    @lru_cache(None)
    def rec(L,D):
        if not L:return True
        a=L&-L
        for p in P:
            if p&a and not (p&~L) and rec(L^(p&~D),D&~p):return True
        return False
    for p in P:
        if rec(left^(p&~double),double&~p):
            rows.append(p)
            if len(rank(rows))==len(rank(rows+[target])):return True
    return False
def trial(E,X,Y,stats):
    n=1+max(map(max,E));m=len(E)
    P=pms(n,E)
    A=mask([E.index(t) for t in X]);B=mask([E.index(t) for t in Y])
    PA=[p for p in P if p&A==p];PB=[p for p in P if p&B==p]
    forced=[A^B]
    for S,T in [(A,PA),(B,PB)]:
        if len(T)==6 and all(sum(p>>i&1 for p in T)==2 for i in bits(S)):forced+=T
        else:decomposition(T,S,S,forced,A)
    stats['cases']+=1
    if len(rank(forced))==len(rank(forced+[A])):
        stats['separate']+=1;return
    if decomposition(P,A|B,A&B,forced,A):
        stats['joined']+=1;return
    stats['open']+=1
    if stats['open']<=3:print('open',X,Y,len(P))
    return P,A,B,forced

def relab(X,perm):
    return tuple(sorted(tuple(sorted((perm[x],perm[y]))) for x,y in X))
