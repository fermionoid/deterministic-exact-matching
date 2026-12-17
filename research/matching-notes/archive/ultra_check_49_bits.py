"""Two Petersen graphs sharing an edge. Check crossing trees on the saturated kernel."""
from itertools import combinations
from math import gcd
V=set(range(18))
p=[(i,(i+1)%5) for i in range(5)]+[(5+i,5+(i+2)%5) for i in range(5)]+[(i,i+5) for i in range(5)]
def rename(t,x):return x if x<2 else x+8*t
sides=[{rename(t,x) for x in range(10)} for t in (0,1)]
E=[tuple(rename(t,x) for x in e) for t in (0,1) for e in p if t==0 or e!=(0,1)]
m=len(E)
assert m==29
def cut(S):return {i for i,(a,b) in enumerate(E) if (a in S)!=(b in S)}
def pm(V):
    if not V:
        yield frozenset()
        return
    a=min(V)
    for i,(b,c) in enumerate(E):
        if a in (b,c) and b in V and c in V:
            for M in pm(V-{b,c}):yield M|{i}
rows=list(pm(V))
assert len(rows)==20 and len(set().union(*rows))==29
def project(S,K):
    # Contract the complementary shore to the endpoint K of the common edge.
    return {v if v in S else K for v in V}
def lift(A,S,K):return S&A if K not in A else S&A | (V-S)
def fivecuts(t,k):
    S=sides[t]-{k}
    assert project(S,k)==sides[t]
    out=[]
    for A in combinations(sorted(sides[t]-{0}),5):
        A=set(A)
        edges=[e for e in p if len({rename(t,x) for x in e}&A)==1]
        if len(edges)==5 and len(set().union(*(set(e) for e in edges)))==10:
            out.append(cut(lift(A,S,k)))
    assert len(out)==6 and all({len(M&D) for M in rows}=={1,5} for D in out)
    return out
C=[[fivecuts(t,k) for k in (0,1)] for t in (0,1)]
def tight():
    # Compute one representative per unordered odd cut. Never assume laminarity.
    cuts=[]
    masks=[(1<<a)|(1<<b) for a,b in E]
    for sz in range(3,16,2):
        for T in combinations(range(1,18),sz):
            mask=sum(1<<j for j in T)
            D={i for i,h in enumerate(masks) if h&mask and h&~mask}
            if all(len(M&D)==1 for M in rows):cuts.append(set(T))
    return cuts
def kernel(eq):
    # Solve each homogeneous integer row by a sequence of unimodular operations.
    B=[tuple(int(i==j) for j in range(m)) for i in range(m)]
    for S in eq:
        def w(b):return sum(b[j] for j in S)
        i=next((i for i,b in enumerate(B) if w(b)),None)
        if i is None:continue
        v=B.pop(i)
        for j,u in enumerate(B):
            a,b=w(v),w(u)
            if b==0:continue
            h=gcd(a,b)
            # x*a+y*b=h
            x=pow(a//h,-1,abs(b//h)) if abs(b//h)>1 else 0
            y=(h-x*a)//b
            assert x*a+y*b==h
            v,B[j]=tuple(x*r+y*s for r,s in zip(v,u)),tuple((a*s-b*r)//h for r,s in zip(v,u))
            assert w(B[j])==0
    assert all(sum(b[j] for j in S)==0 for b in B for S in eq)
    return B
def coords(B,D):
    z=[sum(v[i] for i in D) for v in B]
    assert all(x%2==0 for x in z)
    return tuple(x//2%2 for x in z)
def modrank(H):
    B={}
    for M in H:
        v=[int(j in M) for j in range(m)]
        for j in range(m):
            if not v[j]:continue
            if j not in B:
                mlt=pow(v[j],-1,101)
                B[j]=[a*mlt%101 for a in v]
                break
            v=[(a-v[j]*b)%101 for a,b in zip(v,B[j])]
    return len(B)
def run():
    T=tight()
    assert len(T)==2 and T[0]&T[1] and T[0]-T[1] and T[1]-T[0] and V-(T[0]|T[1])
    print("rows",len(rows),"nontrivial tight shores",sorted(map(sorted,T)))
    base=[cut({a}) for a in V]+list(map(cut,T))
    tested=0
    for a in [None]+C[0][0]:
        for b in [None]+C[1][0]:
            slacks=[h for h in (a,b) if h is not None]
            H=[R for R in rows if all(len(R&h)==1 for h in slacks)]
            assert len(set().union(*H))==m
            B=kernel(base+slacks)
            assert len(B)==10-len(slacks) and modrank(H)==len(B)+1
            functions=[]
            for t in (0,1):
                q={coords(B,D) for K in C[t] for D in K}
                assert len(q)==1
                f,=q
                assert any(f)==((a,b)[t] is None)
                if any(f):functions.append(f)
            assert len(functions)==len(set(functions))
            if not slacks:print("saturated rank",len(B),"two functions",functions)
            tested+=1
    print("full-support face restrictions",tested)
if __name__=='__main__':run()
