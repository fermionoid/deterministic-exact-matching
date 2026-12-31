"""Prefix affine integer generators under the first & second Hamiltonian promise.

E[j]=(u,v,w,...) in numbered vertices 0..n-1, cycle[i] joins i to i+1 mod n.
The cheaper phase must be minimum and the other a cheapest remaining matching.
The output lists (w, sorted edge ids) pairs. No edge grouping occurs.
This small verifier uses direct Euclidean elimination for the row lattice.
For a guaranteed polynomial-in-bits HNF use a bit-bounded HNF implementation.
"""
from functools import lru_cache

def promise(n,E,cycle):
    if n<2 or n%2 or len(cycle)!=n or len(set(cycle))!=n:
        raise ValueError("not an even cycle")
    if any(not (0<=a<n and 0<=b<n and a!=b and isinstance(w,int)) for a,b,w,*_ in E):
        raise ValueError("invalid edge")
    if any(j<0 or j>=len(E) or set(E[j][:2])!={i,(i+1)%n} for i,j in enumerate(cycle)):
        raise ValueError("cycle mismatch")
    X,Z=sorted((set(cycle[i::2]) for i in range(2)),key=lambda P:sum(E[j][2] for j in P))
    threshold=sum(E[j][2] for j in Z)
    from tree_cycle import minimum
    # Delete one edge of X. The union over deletions is exactly all other PMs.
    F=[(a,b,w,0) for a,b,w,*_ in E]
    for j in X:
        q=minimum(n,F[:j]+F[j+1:])
        if q is None or q<threshold:
            raise ValueError("the phases need to be first and second")
    return X,Z

def vec(M):
    v={-1:1}
    while M:
        x=M&-M
        v[x.bit_length()-1]=1
        M^=x
    return v

def minus(v,s,w):
    if s:
        for i,x in w.items():
            v[i]=v.get(i,0)-s*x
            if not v[i]:del v[i]
    return v

class Rows:
    def __init__(self):
        self.base={}
    def add(self,M,write=True):
        v=vec(M)
        changed=False
        while v:
            a=min(v)
            b=self.base.get(a)
            if b is not None and v[a]%b[a]==0:
                minus(v,v[a]//b[a],b)
                continue
            changed=True
            if not write:return True
            if b is not None:
                b=dict(b)
                while a in b:
                    v,b=b,minus(v,v[a]//b[a],b)
            self.base[a]=v if v[a]>0 else {k:-x for k,x in v.items()}
            if b is None:break
            v=b
        return changed

def compact(Y):
    B=Rows()
    L=[]
    for w,M in sorted(set(Y)):
        if B.add(M):L.append((w,M))
    return L

def merge(U,V):
    for w,F in U:
        for z,G in V:
            assert F&G==0
            yield w+z,F|G

def generators(n,E,cycle,verify=True):
    if verify:promise(n,E,cycle)
    A=[[[] for _ in range(n)] for _ in range(n)]
    for j,(a,b,w,*_) in enumerate(E):
        A[a][b].append((w,1<<j))
        A[b][a].append((w,1<<j))
    D={}
    @lru_cache(maxsize=None)
    def pair(a,d,c,f):
        cand=[]
        for i,U in D[a,d].items():
            for j,V in D[c,f].items():
                if A[i][j]:
                    cand.extend(merge(merge(U,V),A[i][j]))
        return compact(cand)
    for a in range(n):
        D[a,1]={a:[(0,0)]}
    for d in range(3,n,2):
        for a in range(n):
            cand={}
            for s in (0,2):
                k=a if s else (a+d-2)%n
                for i,U in D[(a+s)%n,d-2].items():
                    cand.setdefault(i,[]).extend(merge(U,A[k][(k+1)%n]))
            for f in range(1,d-1,2):
                b=(a+f)%n
                for g in range(1,d-f,2):
                    U=pair(a,f,(b+g)%n,d-f-g)
                    if U:
                        for i,V in D[b,g].items():
                            cand.setdefault(i,[]).extend(merge(U,V))
            D[a,d]={i:compact(V) for i,V in cand.items()}
    L=[]
    for k in (0,1):
        C=cycle[k::2]
        L.append((sum(E[j][2] for j in C),sum(1<<j for j in C)))
    for a in range(n):
        for d in range(1,n,2):
            L.extend(pair(a,d,(a+d)%n,n-d))
    return [(w,sorted(set(vec(M))-{-1})) for w,M in compact(L)]
