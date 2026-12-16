"""Checks of the neighboring-coefficient construction and the natural
bipartite determinant. Sparse scalar checks do not contract private paths.
"""
from collections import Counter,defaultdict
from heapq import heapify,heappush,heappop
from itertools import permutations,product
from fullrank import Instance, amplify, charge, wanted
from test_fullrank import example, reduce_paths, check_polynomial
from test_response import enumerate_pm
from palette import coefficient


def decode(bound):
    checks=0
    for h in range(3,bound+1):
        B=6*h
        # a = flag. With the anchor used, at least one real edge is blue.
        # With it unused, at most h-1 real edges can be selected.
        cand=[(k,r,a) for k in range(h+1) for a in [0,1] if a<=k<=h-1+a
              for r in range(k-a+1)]
        raw=Counter((charge(h,i,j,u,v),x,y) for (i,u,x),(j,v,y) in product(cand,repeat=2))
        for r in range(h):
            qA=3*(2*h*B+2*r)-1
            qB=3*(3*h*B-3*r)-1
            f=9*h*B+qA
            T=f+6*B+10
            codes=Counter()
            for (z,a,b),v in raw.items():
                codes[3*z+qA*(1-a)+qB*b]+=v
            for copy,(j,c) in product([0,1],[(0,0),(1,0),(1,1)]):
                tag=3*charge(h,*wanted(h,r,copy,j,c))+(qA+qB if copy==1 else 0)
                assert codes[tag]==1 and T-tag>=5
                if j==0:assert tag==f+(1 if copy==0 else -1)
                checks+=1
    return checks


def get_data(k):
    if k<8:return example(k)
    if k in [8,9]:
        return 4,[(0,2,k-8),(1,3,k-8)],2*(k-8),True
    if k==10:
        return 4,[],1,False
    if k==11:
        return 6,[(i,(i+1)%6,i%2) for i in range(6)],2,False
    raise ValueError(k)


def check(k):
    n,es,r,bip=get_data(k)
    a=Instance(n,es,r,bip,adjacent=True)
    N,edges,T=a.order,a.edges,a.target
    assert len(set((u,v) for u,v,c in edges))==len(edges)
    if bip:assert all(u<N//2<=v for u,v,c in edges)
    adj=defaultdict(list)
    for u,v,c in edges:adj[u].append(v);adj[v].append(u)
    seen=set();todo=[0]
    while todo:
        u=todo.pop()
        if u not in seen:
            seen.add(u)
            todo+=adj[u]
    assert len(seen)==N
    matches=[m for m in enumerate_pm(n,es) if sum(es[e][2] for e in m)==r]
    q=reduce_paths(N,edges)
    data=check_polynomial(N,edges,q)
    raw=check_polynomial(N,edges,q,signed=False)
    mult=a.h+1 if bip else 1
    assert set(data)=={T-1,T+1} and data[T-1]==data[T+1]
    assert abs(data[T+1])==mult*mult
    assert (T in raw)==bool(matches)
    out=dict(n=N,m=len(edges),T=T,amplitude=data[T+1],solutions=raw.get(T,0))
    if matches:
        covered=set()
        for witness in a.cover(matches[0]):covered.update(witness)
        assert covered==set(range(len(edges)))
        edits=[a.paths['real',0,e,0][0] for e in list(matches[0])+[len(es)]]
        for j in range(len(edits)):
            assert T not in check_polynomial(N,edges,q,edits[:j])
        signal=check_polynomial(N,edges,q,edits)
        assert abs(signal[T])==mult
        out.update(covered=len(covered),edits=len(edits),signal=signal[T])
    return out


def parity(order):
    visited=set()
    sign=1
    for u in range(len(order)):
        if u in visited:continue
        j=u
        while j not in visited:
            visited.add(j)
            j=order[j]
            if j!=u:sign=-sign
    return sign


def sparse_det(N,edges,left,y,p,weights=None):
    """Gaussian elimination directly on the binary bipartite input."""
    n=N//2
    rows,cols={},{}
    for i in range(N):
        if left(i):rows[i]=len(rows)
        else:cols[i]=len(cols)
    assert len(rows)==len(cols)==n
    A=[{} for _ in range(n)]
    C=[set() for _ in range(n)]
    for index,(u,v,red) in enumerate(edges):
        if u in cols:u,v=v,u
        i,j=rows[u],cols[v]
        assert j not in A[i]
        val=1 if weights is None else weights.get(index,1)
        A[i][j]=val*(y if red else 1)%p
        if not A[i][j]:
            del A[i][j]
            continue
        C[j].add(i)
    todo=[(len(t),i) for i,t in enumerate(A)]
    heapify(todo)
    row_order=[]
    col_order=[]
    det=1
    while todo:
        d,i=heappop(todo)
        row=A[i]
        if row is None or len(row)!=d:continue
        if not d:return 0
        j=min(row,key=lambda j:(len(C[j]),j))
        piv=row[j]
        val=pow(piv,-1,p)
        det=det*piv%p
        for k in row:C[k].remove(i)
        row_order.append(i);col_order.append(j)
        for a in list(C[j]):
            line=A[a]
            mult=line[j]*val%p
            for b,f in row.items():
                x=(line.get(b,0)-mult*f)%p
                if x:
                    line[b]=x
                    C[b].add(a)
                else:
                    line.pop(b,None)
                    C[b].discard(a)
            heappush(todo,(len(line),a))
        A[i]=None
    assert len(row_order)==n
    return parity(row_order)*parity(col_order)*det%p


def natural(index,k):
    n,es,r,bip=get_data(index)
    assert bip
    a=Instance(n,es,r,bip,adjacent=True)
    N,edges=a.order,a.edges
    if k:
        N,edges,_=amplify(N,edges,k)
        def left(i):
            v,j=divmod(i,2*k-1)
            return (v<a.order//2)==(j<k)
    else:
        def left(i):return i<N//2
    p=1000003
    scale=None
    for y in (1,p-1,2,11):
        value=sparse_det(N,edges,left,y,p)
        expected=(a.h+1)**2*(pow(y,a.target-1,p)+pow(y,a.target+1,p))%p
        if scale is None:scale=value*pow(expected,-1,p)%p
        assert scale in [1,p-1] and value==scale*expected%p
    return dict(k=k,vertices=N,edges=len(edges),points=4,sign=1 if scale==1 else -1)


def even_chains():
    es=[(0,i,0) for i in [1,2,3]]+[(4,i,i==2) for i in [1,2,3]]+[(3,5,1)]
    tests=0
    for perm in permutations(range(6)):
        g=[(min(perm[u],perm[v]),max(perm[u],perm[v]),z) for u,v,z in es]
        d=check_polynomial(6,g,reduce_paths(6,g))
        for r in range(4):
            assert d.get(r,0)==coefficient(6,g,[1]*len(g),r)
            tests+=1
    return tests


def run(kind,x=0,y=0):
    if kind=='decode':return decode(x)
    if kind=='graph':return check(x)
    if kind=='natural':return natural(x,y)
    if kind=='even':return even_chains()
    raise ValueError(kind)


if __name__=='__main__':
    import json,sys
    print(json.dumps(run(sys.argv[1],*map(int,sys.argv[2:]))))
