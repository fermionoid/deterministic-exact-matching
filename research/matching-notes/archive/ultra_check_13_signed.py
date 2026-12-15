"""Signed families and minimum width for small, fixed matchings.
Large examples check the parameters only, never expand the exponential DP."""
from math import comb
from functools import lru_cache
import spine_parity as paper


def runs(mask):
    return bin(mask).count('01')+(1 if mask else 0)


def spine_edges(n):
    return [(i,i+1,0,0) for i in range(n-1)]


def matching_width(pairs):
    """Independent optimization over ALL binary decompositions, exponential."""
    union=[0]*(1<<len(pairs))
    for t in range(1,len(union)):
        i=(t&-t).bit_length()-1
        a,b=pairs[i]
        union[t]=union[t^(1<<i)]|(1<<a)|(1<<b)
    @lru_cache(None)
    def find(s):
        if s==0:return 0
        w=runs(union[s])
        if s&(s-1)==0:return w
        best=len(pairs)*2
        part=(s-1)&s
        while part:
            if part<(s^part):
                best=min(best,max(w,find(part),find(s^part)))
            part=(part-1)&s
        return best
    return find(len(union)-1),union


def grid(k):
    # The k*k cells, first in row-major order, then in column-major order.
    n=2*k*k
    P=spine_edges(n)
    C=[(k*i+j,k*k+k*j+i,-1,1) for i in range(k) for j in range(k)]
    assert sorted(z for u,v,c,p in C for z in (u,v))==list(range(n))
    assert all((v-u)%2==1 and v-u>=3 for u,v,c,p in C)
    return n,P+C,list(range(n-1))


def cells(k):
    n,E,S=grid(k)
    a=paper.guaranteed_cap(n,E,S)
    assert paper.potential2(n,E,S) is None and a==k*k
    print('grid',k,'n',n,'negative matching',k*k,'computed cap',a,
          'width lower bound',(k+1)//2,'odd optimum',-k*k)
    if k==3:
        w,uu=matching_width([e[:2] for e in E[n-1:]])
        lower=min(runs(uu[s]) for s in range(len(uu)) if 3<=bin(s).count('1')<=6)
        assert w>=lower>=(k+1)//2
        print('3x3 exact tree width',w,'balanced-set minimum',lower)


def bad_fallback(q):
    n=4*q
    E=spine_edges(n)
    E.extend((4*j+1,4*j+3,-2,0) for j in range(q))
    E.extend((4*j,4*j+2,2,0) for j in range(q))
    E.append((0,n-1,-1,1))
    S=list(range(n-1))
    y=[(-1)**i for i in range(n)]
    assert [j for j,(u,v,w,p) in enumerate(E) if y[u]+y[v]>w]==[len(E)-1]
    assert all(y[u]+y[v]==w for u,v,w,p in E[:-1])
    assert paper.potential2(n,E,S) is None
    assert paper.guaranteed_cap(n,E,S)==n//2
    return n,E,S


def loose_graph_bound(q):
    n=4*q+2
    E=spine_edges(n)
    E.extend((4*j+1,4*j+4,-1,0) for j in range(q))
    E.extend([(0,n-1,q+1,0),(0,3,0,1)])
    S=list(range(n-1))
    assert all((u-v)%2 for u,v,_,_ in E)
    assert paper.potential2(n,E,S) is None
    assert paper.guaranteed_cap(n,E,S)==n//2
    return n,E,S


def verify_small(n,E,S,expected):
    adj=[[] for i in range(n)]
    for j,(u,v,w,p) in enumerate(E):
        adj[u].append((v,j)); adj[v].append((u,j))
    all_edges=set()
    def gen(mask):
        if not mask:
            yield ()
            return
        i=(mask&-mask).bit_length()-1
        for j,e in adj[i]:
            if mask>>j&1:
                for m in gen(mask^(1<<i)^(1<<j)):
                    yield (e,)+m
    opt={}
    for m in gen((1<<n)-1):
        all_edges.update(m)
        v=sum(E[j][3] for j in m)%2
        tup=(sum(E[j][2] for j in m),sum(j>=n-1 for j in m),sum(E[j][2]<0 for j in m))
        opt[v]=min(opt.get(v,tup),tup)
    assert all_edges==set(range(len(E))) and opt==expected,(opt,expected)
    if n<=12:
        ans=paper.solve(n,E,S)
        assert {t:r[0] for t,r in ans.items()}=={t:r[0] for t,r in opt.items()}


def counting():
    m,L=73,7
    possible=sum(comb(2*m+1,2*i) for i in range(1,L+1))
    balanced=min(comb(m,r) for r in range((m+2)//3,(2*m)//3+1))
    assert possible<balanced
    print('count bound',m,L,possible,balanced)
    assert 101**50<2*100**50
    for m in range(101,500,2):
        L=m//100
        assert 2*sum(comb(2*m+1,j) for j in range(2*L+1))<comb(m,(m+2)//3)


if __name__=='__main__':
    counting()
    for k in [3,5,7,15,31]:
        cells(k)
    for q in range(1,9):
        verify_small(*bad_fallback(q),{0:(0,0,0),1:(-1,1,1)})
        verify_small(*loose_graph_bound(q),{0:(0,0,0),1:(0,1,0)})
    for q in [10,25,100]:
        for fun in [bad_fallback,loose_graph_bound]:
            n,E,S=fun(q)
            print(fun.__name__,q,'n',n,'cap',n//2,'at least 2^%d-1 states'%(n//2))
