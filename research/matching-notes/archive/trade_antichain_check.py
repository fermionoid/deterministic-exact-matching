"""Exact small-instance checks for the antichain interpolation bound."""
from itertools import combinations_with_replacement
from collections import defaultdict,Counter
from math import comb
from random import Random

def allsub(x):
    y=x
    while True:
        yield y
        if y==0:return
        y=(y-1)&x

def minimum(entries,p):
    m=Counter()
    for u,c in entries:
        for z in allsub(u):m[z]+=c
    return min((z for z,v in m.items() if (v%p if p else v)),key=int.bit_count)

def rank_on(points,L,p):
    # Hilbert function including all degrees <=L. Work mod an odd
    # prime for an integer lower bound in the integer experiment.
    piv={}
    col=defaultdict(list)
    for i,x in enumerate(points):
        for m in allsub(x):
            if m.bit_count()<=L:col[m].append(i)
    for supp in col.values():
        v=[0]*len(points)
        for i in supp:v[i]=1
        for i,y in enumerate(v):
            if y==0:continue
            if i not in piv:
                inv=pow(y,-1,p)
                piv[i]=[z*inv%p for z in v]
                break
            v=[(z-y*w)%p for z,w in zip(v,piv[i])]
    return len(piv)

def verify(data,S,p,st):
    j=S.bit_count()
    X=defaultdict(dict)
    for u,c in data:X[u&S][u&~S]=c
    assert len(X)==2**j
    D=len({frozenset(terms) for terms in X.values()})
    L=(j-1)//2
    h=len(data)
    st[p,j]+=1
    assert 3**(2*j)*4**j<=(12*D*h)**2*8**j
    if j==0:return
    # Verify that the support of each column is an antichain.
    cols=defaultdict(set)
    for x,row in X.items():
        for y in row:cols[y].add(x)
    for support in cols.values():
        for x in support:
            assert all(a==x or a not in support for a in allsub(x))
    for b in range(L+1):
        a=L-b
        U={x for x,row in X.items() if D*len(row)>2**a}
        K=sum(comb(j,i) for i in range(b+1))
        assert len(U)>=K
        if len(U)<2**j:
            st['partial',j]+=1
            assert rank_on(U,b,p or 1000000007)==K
        used=set().union(*(X[x].keys() for x in X if x not in U))
        assert len(used)<=2**a
    # Test the degree transfer on monomials in outside bits
    if j>1:
        Y=set().union(*(v.keys() for v in X.values()))
        for m in {z for y in Y for z in allsub(y) if z.bit_count()<j}:
            V={x:(-1)**(j-x.bit_count())*sum(c for y,c in row.items() if y&m==m)
               for x,row in X.items()}
            for z in X:
                if z.bit_count()<=m.bit_count():continue
                v=sum((-1)**(z.bit_count()-x.bit_count())*V[x] for x in allsub(z))
                assert not (v%p if p else v)

def run(n):
    rng=Random(2526)
    st=Counter()
    for m in range(1,n+1):
        for W in combinations_with_replacement(range(1,5),m):
            g=defaultdict(list)
            for s in range(1<<m):
                k=sum(w for i,w in enumerate(W) if s>>i&1)
                g[k].append(s)
            sign=rng.getrandbits(m)
            for t,part in g.items():
                if t>sum(W)//2:continue
                for p in (0,2,3):
                    L=[(s,(-1)**(s&sign).bit_count() if p==0 else rng.randrange(1,p)) for s in part]
                    verify(L,minimum(L,p),p,st)
    print(st,flush=True)
    print('tested',sum(a for (k,j),a in st.items() if k!='partial'))

if __name__=='__main__':
    run(10)
