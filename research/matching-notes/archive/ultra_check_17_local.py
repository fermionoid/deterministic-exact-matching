"""Integer perturbation coefficients, and independent rectangular matrix tests."""
from collections import defaultdict,Counter
from itertools import combinations
from math import prod,comb,isqrt
from ultra_check_17_enum import Graph,hidden,expected

P=1000003
assert all(P%d for d in range(2,isqrt(P)+1))


def echelon(A):
    rows=[list(row) for row in A]
    columns=[]
    det=1
    for j in range(len(A[0])):
        i=len(columns)
        p=next((h for h in range(i,len(A)) if rows[h][j]%P),None)
        if p is None:
            continue
        if i!=p:
            rows[i],rows[p]=rows[p],rows[i]
            det=-det
        v=rows[i][j]%P
        det=det*v%P
        t=pow(v,-1,P)
        rows[i]=[a*t%P for a in rows[i]]
        for h in range(i+1,len(A)):
            b=rows[h][j]%P
            if b:
                rows[h]=[(x-b*y)%P for x,y in zip(rows[h],rows[i])]
        columns.append(j)
        if len(columns)==len(A):
            break
    return rows,columns,det


def evaluate(G,x,z):
    # Cofactors of the rectangular bipartite matrix, all at one field element.
    n=len(G.L)
    A=[[0]*(n+1) for _ in G.L]
    for (u,v,c),a in zip(G.E,x):
        A[G.L.index(u)][G.R.index(v)]=(a*z if c else a)%P
    rows,cols,d=echelon(A)
    out=[0]*(n+1)
    if len(cols)<n:
        return out
    f=next(iter(set(range(n+1))-set(cols)))
    out[f]=d*(-1)**(n*(n-1)//2+n+f)%P
    for i in range(n-1,-1,-1):
        j=cols[i]
        out[j]=-sum(a*b for a,b in zip(rows[i],out))%P
    assert all(sum(a*b for a,b in zip(row,out))%P==0 for row in A)
    return out


def interpolate(values):
    # Newton interpolation on 0,1,...,n in the prime field.
    coeff=[0]*len(values)
    b=[1]
    y=list(values)
    for j in range(len(values)):
        for i,a in enumerate(b):
            coeff[i]=(coeff[i]+a*y[0])%P
        y=[(v-u)%P for u,v in zip(y,y[1:])]
        inv=pow(j+1,-1,P)
        b=[(u-j*v)*inv%P for u,v in zip([0]+b,b+[0])]
    return coeff


def modular(G,x):
    n=len(G.L)
    Y=[evaluate(G,x,z) for z in range(n+1)]
    F={v:interpolate(row) for v,row in zip(G.R,zip(*Y))}
    D={('f',v,t):a for v,row in F.items() for t,a in enumerate(row) if a}
    for u,v,c in G.E:
        if c:
            e=G.ids[u,v]
            for t,z in enumerate(F[v]):
                key=('q',u,t)
                D[key]=(D.get(key,0)-x[e]*z)%P
    return {key:z for key,z in D.items() if z}


def trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def simple(row):
    a=trim(row[:])
    if not a or not a[0]:
        return False
    b=trim([i*v%P for i,v in enumerate(a) if i])
    while b:
        inv=pow(b[-1],-1,P)
        while len(a)>=len(b):
            t=a[-1]*inv%P
            for i,v in enumerate(reversed(b)):
                a[-i-1]=(a[-i-1]-t*v)%P
            trim(a)
        a,b=b,a
    return len(a)==1


def certify(G,x,keys):
    D=modular(G,x)
    assert set(D)==keys,(G.k,len(keys-set(D)),len(set(D)-keys))
    b=2*G.k+3
    F=[[D.get(('f',v,t),0) for t in range(b+1)] for v in G.R]
    Q=[[D.get(('q',v,t),0) for t in range(b)] for v in G.L]
    assert all(simple(row) for row in F)
    assert len(echelon(F)[1])==b+1
    assert len(echelon(Q)[1])==b
    return D


def expansion(terms,x,r):
    # Entire coefficient of each squarefree perturbation monomial up to degree r.
    out=Counter()
    for sign,M in terms:
        base=sign*prod(x[e] for e in M)
        ordered=sorted(M)
        for d in range(r+1):
            for T in combinations(ordered,d):
                out[T]+=base//prod(x[e] for e in T)
    return {T:a for T,a in out.items() if a}


def blocks(G):
    out=[]
    for i in range(1,G.k+1):
        x,y,z='X'+str(i),'Y'+str(i),'Z'+str(i)
        out.append({G.ids[x,x],G.ids[x,y],G.ids[z,x],G.ids[z,y]})
    return out


def all_local(k):
    G=Graph(k,True)
    x=G.assignment()
    cnt,signed,T=G.enumerate(x,True)
    assert set(T)==hidden(k)
    old=expected(k,False)
    D=certify(G,x,old)
    assert {key:t%P for key,t in signed.items() if t%P}==D
    assert {key for key in signed if signed[key]}==old
    assert set(cnt)==old|hidden(k)
    B=blocks(G)
    for key,terms in T.items():
        A=expansion(terms,x,k if k<=4 else k-1)
        if k<=4:
            assert len(A)==4**k
            for S in A:
                assert len(S)==k and all(len(set(S)&b)==1 for b in B)
        else:
            assert not A
    size=sum(comb(len(x),s) for s in range(k))
    print('Taylor',k,'per coordinate below k',size,'degree k nonzero',4**k if k<=4 else 'not computed',flush=True)


def staircase(k):
    G=Graph(k,True)
    H0=Graph(k,False)
    x=G.assignment()
    assert G.E[:len(H0.E)]==H0.E
    old=expected(k,False)
    certify(H0,H0.assignment(),old)
    steps=[]
    for i in range(k+1):
        if i:
            x[G.ids['Z'+str(i),'X'+str(i)]]+=1
        D=certify(G,x,old if i<k else expected(k,True))
        steps.append(len(D))
    print('staircase',k,'visible modulo prime',steps,'max value',max(x),flush=True)


if __name__=='__main__':
    for k in range(2,8):
        staircase(k)
    for k in range(2,6):
        all_local(k)
