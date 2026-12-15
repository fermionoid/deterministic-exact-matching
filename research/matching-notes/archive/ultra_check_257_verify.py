"""Exact checks for all difficult prefix count types and for concrete-edge splitting.
No LP, graph library, or floating point arithmetic. See ultra_review_257.md.
"""
from itertools import product
from fractions import Fraction as F
from collections import Counter
from random import Random

Q=(2,3,23)
M=(5,5,3)
n=sum(q*m for q,m in zip(Q,M))
r=n//2
B=tuple((i,b) for i,q in enumerate(Q) for b in range(q))
V=tuple((i,b,x) for i,b in B for x in range(M[i]))
C={b:[v for v in V if v[:2]==b] for b in B}
assert n==len(V)==94 and r==47

def red_counts():
    """Enumerate whole perfect matching red-count options. A superset suffices."""
    hits=Counter(2*a+3*b+23*c for a,b,c in product(range(6),range(6),range(4)))
    assert not hits[r] and hits[r-1] and hits[r+1]
    print('missing red totals:',sorted(set(range(n+1))-hits.keys()))

def hard(k):
    a,b,c=k
    assert (a+b+c)%2
    if k==(0,0,1):return (F(-23,5),F(-23,5),F(1))
    if k==(2,3,22):return (F(23,5),F(23,5),F(-1))
    X,Y=23*a-2*c,23*b-3*c
    norm=abs(X)+abs(Y)
    assert norm>=9
    d=F(23,norm)
    u,v=(d*((x>0)-(x<0)) for x in (X,Y))
    return u,v,-(2*u+3*v)/23

def verify_types():
    tab={};tot=pairs=0
    for a,b,c in product(range(3),range(4),range(24)):
        if not (a+b+c)%2:continue
        k=a,b,c
        D=hard(k)
        assert sum(t*q for t,q in zip(D,Q))==0
        assert sum(t*q for t,q in zip(D,k))==1
        assert all(abs(t)<=m for t,m in zip(D,M))
        if k not in ((0,0,1),(2,3,22)):
            val=abs(23*a-2*c)+abs(23*b-3*c)
            tab[a,b]=min(val,tab.get((a,b),1000))
        tot+=1
        for i,j in product(range(3),repeat=2):
            # u is in a chosen block, v is outside. Distinct blocks if i=j.
            if k[i] and k[j]<Q[j]:
                assert abs(D[i]-1)<=M[i]-1 and abs(D[j]+1)<=M[j]-1
                pairs+=1
    print('hard k types, feasible ordered component pairs:',tot,pairs)
    for a in range(3):print([tab[a,b] for b in range(4)])

def directions(A,u,v):
    """A precedes the pair (u,v); give d_u=1,d_v=-1 or reverse the vector."""
    assert len(A)%2==0 and not ({u,v}&A) and u!=v
    U,W=u[:2],v[:2]
    d=dict.fromkeys(V,F(0));d[u]=F(1);d[v]=F(-1)
    if U==W:return d,'same'
    other_u=[x for x in C[U] if x!=u]
    other_v=[x for x in C[W] if x!=v]
    for x in other_u:
        for y in other_v:
            if (x in A)==(y in A):
                d[x]=F(-1);d[y]=F(1)
                return d,'parallel'
    if other_u[0] not in A:
        e,mode=directions(A,v,u)
        return {x:-z for x,z in e.items()},mode+'-reversed'
    for block in B:
        if block==U or block==W:continue
        inner=[x for x in C[block] if x in A]
        outer=[x for x in C[block] if x not in A]
        if inner and outer:
            d[other_u[0]]=F(-1);d[other_v[0]]=F(1)
            d[inner[0]]=F(1);d[outer[0]]=F(-1)
            return d,'third'
    K=A|{u}
    k=tuple(sum(C[i,b][0] in K for b in range(Q[i])) for i in range(3))
    D=hard(k)
    for block in B:
        rest=[x for x in C[block] if x!=u and x!=v]
        t=(D[block[0]]-(U==block)+(W==block))/len(rest)
        for x in rest:d[x]=t
    return d,'hard'

def vector_check(A,u,v):
    d,mode=directions(A,u,v)
    assert d[u]==1 and d[v]==-1
    assert min(d.values())>=-1 and max(d.values())<=1
    assert sum(d.values())==sum(d[x] for x in A)==0
    for i,q in enumerate(Q):
        assert len({sum(d[x] for x in C[i,b]) for b in range(q)})==1
    return d,mode

def edges(step):
    # step +1 for rows, -1 for columns. First entry is the scanned vertex.
    return [(x,y,h) for x in V for h in (0,1)
            for y in C[x[0],(x[1]+step*h)%Q[x[0]]]]

def flow_check(A,u,v,step):
    """Check the two steps in full, including all edge vectors, for these inputs."""
    d,mode=vector_check(A,u,v)
    E=edges(step)
    X=[F(1,2*M[x[0]]) for x,y,h in E]
    total=[F(0)]*len(E)
    for sign in (1,-1):
        node_sum=None
        for scanned,prior in ((u,A),(v,A|{u})):
            color=(1+sign*d[scanned])/2
            z=[(1+(2*h-1)*sign*d[x])/(2*M[x[0]]) for x,y,h in E]
            accum=[F(0)]*len(E);mass=F(0)
            m=M[scanned[0]]
            for edge in E:
                x0,y0,h0=edge
                if x0!=scanned or h0!=color:continue
                p=F(1,2*m)
                mass+=p
                rows=dict.fromkeys(V,F(0))
                cols=rows.copy()
                red=past=F(0)
                for j,(x,y,h) in enumerate(E):
                    if x==x0:w=p*int((x,y,h)==edge)
                    elif y==y0:w=F(0)
                    elif y[:2]==y0[:2]:w=p*z[j]*m/(m-1)
                    else:w=p*z[j]
                    assert w>=0
                    accum[j]+=w
                    rows[x]+=w;cols[y]+=w
                    if h:
                        red+=w
                        if x in prior:past+=w
                assert set(rows.values())==set(cols.values())=={p}
                assert red==r*p
                assert past==p*(len(A)//2+((sign==1) and scanned==v))
            assert mass==F(1,2)
            assert accum==[t/2 for t in z]
            if node_sum is None:node_sum=accum
            else:assert node_sum==accum
        total=[a+b for a,b in zip(total,node_sum)]
    assert total==X
    return mode

def cases():
    # Canonical representatives for the hard patterns, including the exceptional pair.
    for k in product(range(3),range(4),range(24)):
        if sum(k)%2==0:continue
        K={x for x in V if x[1]<k[x[0]]}
        for i,j in product(range(3),repeat=2):
            if k[i] and k[j]<Q[j]:
                u,v=(i,0,0),(j,k[j],0)
                yield K-{u},u,v

if __name__=='__main__':
    red_counts()
    verify_types()
    assert set(edges(1))=={(y,x,h) for x,y,h in edges(-1)}
    print('edges:',len(edges(1)))
    hist=Counter()
    tests={}
    for A,u,v in cases():
        _,mode=vector_check(A,u,v)
        assert mode=='hard'
        hist[mode]+=1
        tests.setdefault((mode,u[0],v[0]),(A,u,v))
        if len(A) in (2,n-4):tests.setdefault(('extreme',len(A)),(A,u,v))
    rng=Random(257)
    for i in range(300):
        order=rng.sample(V,n)
        t=2*rng.randrange(r)
        A=set(order[:t]);u,v=order[t:t+2]
        _,mode=vector_check(A,u,v)
        hist[mode]+=1
        tests.setdefault((mode,), (A,u,v))
    u,v=V[0],V[-1]
    A=set(C[u[:2]])-{u}
    A.update(C[1,0][:2])
    for x,y in [(u,v),(v,u)]:
        _,mode=vector_check(A,x,y)
        assert mode.startswith('third')
        hist[mode]+=1
        tests[mode,]=A,x,y
    print('vertex checks:',hist)
    flows=Counter(flow_check(*abc,step) for abc in tests.values() for step in (1,-1))
    print('explicit arc checks (pairs of rows or columns):',flows)

