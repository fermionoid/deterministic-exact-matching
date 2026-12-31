"""Independent certificates for the signed-filter question (F_2).
Enumerate genuine perfect matchings by recursive bipartite search.
Compute the initial weight component by intersections of arbitrary columns,
without parsing the gadgets or assuming any leading-degree formula."""
from math import factorial
from itertools import product
from collections import Counter
from functools import lru_cache
import sys

def build(b,k,middle=True):
    # Row and column names per module: (A,B,R,Q), (a,b,S,P).
    blocks=[];data=[];ring=[];joins=[];aux=[]
    def module(i):
        t=len(blocks);blocks.append(i);ring[i].append(t);return t
    ring=[[] for _ in range(b)]
    for i in range(b):data.append([module(i)for _ in range(k)])
    for i in range(b-1):joins.append((module(i),module(i+1)))
    if middle:aux=[module(0),module(0)]
    L=len(blocks)
    edges=set()
    for t in range(L):
        for x,y in [(0,0),(0,1),(1,0),(1,1),(0,2),(1,2),(2,0),(2,3),(3,2)]:
            edges.add((4*t+x,4*t+y))
    for G in ring:
        for t,u in zip(G,G[1:]+G[:1]):edges.add((4*t+3,4*u+3))
    def ab(t):return (4*t,4*t+1)
    maxctrl=[]
    for t,u in joins:
        edges.remove(ab(t));edges.remove(ab(u))
        x=(4*t,4*u+1);z=(4*u,4*t+1)
        edges.update([x,z]);maxctrl.append(x)
    if middle:maxctrl.append(ab(aux[0]))
    datahigh=[[(ab(t),(4*t,4*t))for t in group]for group in data]
    first=maxctrl+[v for g in datahigh for pair in g for v in pair]
    E=first+sorted(edges-set(first))
    assert len(E)==len(edges)==10*L
    # Descending numbers, so the row position in E is not its weight.
    marks={ab(t)for t in aux}
    redrows=set([x for x in range(4*L)if x not in {4*t for t in aux}][:2*L-1])if middle else set()
    color=[int(x in redrows or (x,y) in marks)for x,y in E]
    cut={E.index(a)for g in datahigh for c,a in g}
    return 4*L,E,color,(2*L if middle else 0),cut

def enumerate_pm(N,E):
    A=[[]for _ in range(N)]
    for i,(x,y) in enumerate(E):A[x].append((y,i))
    full=(1<<N)-1
    @lru_cache(None)
    def go(rows,cols):
        if rows==0:return (0,)
        pivot=None;available=[None]*4
        rr=rows
        while rr:
            m=rr&-rr;rr-=m;x=m.bit_length()-1
            curr=[(y,i)for y,i in A[x]if (cols>>y)&1]
            if not curr:return ()
            if len(curr)<len(available):
                pivot=x;available=curr
        return tuple((1<<i)|t for y,i in available for t in go(rows^(1<<pivot),cols^(1<<y)))
    result=go(full,full)
    go.cache_clear()
    return result

def check_connected(N,E):
    A=[set()for _ in range(2*N)]
    for i,j in E:A[i].add(N+j);A[N+j].add(i)
    assert max(map(len,A))==3
    V={0};Q=[0]
    for v in Q:
        for w in A[v]-V:Q.append(w);V.add(w)
    assert len(V)==2*N and len(E)==len(set(E))

def initial(cols,h):
    # Use ordered tuples WITH repetition. At first odd order they must
    # already be repetition-free, else their support was shorter.
    D={(1<<h)-1:(0,1)}
    m=len(cols)
    for j in range(m+1):
        odd=[(z,c) for T,(z,c) in D.items() if T.bit_count()%2]
        if odd:
            best=max(z for z,c in odd)
            q=sum(c for z,c in odd if z==best)
            assert q%factorial(j)==0
            return j,best,q//factorial(j)
        H={}
        for T,(z,c) in D.items():
            for e,col in enumerate(cols):
                U=T&col
                if not U:continue
                w=z+m-e
                prev=H.get(U)
                if prev is None or prev[0]<w:H[U]=(w,c)
                elif prev[0]==w:H[U]=(w,prev[1]+c)
        D=H
    raise AssertionError('nonempty but no initial component')

def verify(b,k,middle=True):
    N,E,color,r,cut=build(b,k,middle)
    check_connected(N,E)
    red=sum(bit<<i for i,bit in enumerate(color))
    P=enumerate_pm(N,E)
    count=Counter((x&red).bit_count()for x in P)
    F=[x for x in P if (x&red).bit_count()==r]
    m=len(E);h=len(F)
    cols=[sum(1<<j for j,x in enumerate(F)if x>>i&1)for i in range(m)]
    assert min(cols)>0
    j,best,q=initial(cols,h)
    ctrl=b-1+int(middle)
    assert j==k*b+ctrl and h==2**(j+b) and q==k**b
    if middle:assert set(count)=={r-1,r,r+1}
    rows=set();cc=set()
    for T in product(range(k),repeat=b):
        S=set(range(ctrl))|{ctrl+2*(g*k+a)+(a==T[g])for g in range(b)for a in range(k)}
        U=(1<<h)-1
        for i in S:U&=cols[i]
        assert U.bit_count()%2 and sum(m-i for i in S)==best
        rows.add(frozenset(S&cut));cc.add(frozenset(S-cut))
    assert len(rows)==len(cc)==q
    print('b,k,mid=',b,k,int(middle),'V,m=',2*N,m,'layers',sorted(count.items()),
          'j,Delta,maxWeight,rank=',j,h//2**j,best,q,flush=True)

if __name__=='__main__':
    for b,k,mid in [(1,2,False),(1,3,False),(1,2,True),(1,3,True),(1,5,True),
                    (2,2,True),(2,3,True)]:
        verify(b,k,mid)
    if '--small' in sys.argv:
        N,E,C,r,cut=build(1,2,False)
        print('N,r=',N,r,'(weight,L,R,cut-side) in 0-based row/column names')
        for e,(x,y)in enumerate(E):print(len(E)-e,x,y,int(e in cut))

