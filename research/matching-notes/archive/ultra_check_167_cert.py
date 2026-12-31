"""Independent exhaustive checks for the pair test and the actual PM reduction.
All graph edges have explicit physical endpoints after the last expansion."""
from collections import Counter
from itertools import combinations,product
from functools import lru_cache
from math import comb,prod
from fractions import Fraction

def L(rows):
    # Decimal coordinates not needed, columns converted to unlabelled partitions.
    parts=set()
    for col in zip(*rows):
        A={}
        for i,x in enumerate(col):A[x]=A.get(x,0)|(1<<i)
        parts.add(tuple(sorted(A.values())))
    @lru_cache(None)
    def go(M):
        best=Fraction(1)
        for part in parts:
            g=[x&M for x in part if x&M]
            if len(g)>=2:
                best=max(best,sum(go(x)for x in g)/2)
        return best
    return go((1<<len(rows))-1)

def pair_rows(n):
    return [tuple(1 if i==a else 2 if i==b else 0 for a,b in combinations(range(n),2))
            for i in range(n)]

def net(n):
    pairs=list(combinations(range(n),2));number={p:i for i,p in enumerate(pairs)}
    edges=[(x,x,0,0,-1)for x in range(len(pairs))]
    for i in range(n):
        G=[a for a in range(n)if a!=i]
        for a,b in zip(G,G[1:]+G[:1]):
            edges.append((number[tuple(sorted((i,a)))],number[tuple(sorted((i,b)))],
                          int(b<a),int(b>i)-int(a>i),i))
    return len(pairs),edges

def all_pm(N,E):
    adj=[[]for _ in range(N)]
    for i,(x,y,*_)in enumerate(E):adj[x].append((y,i))
    @lru_cache(None)
    def gen(free):
        if not free:return (0,)
        return tuple((1<<e)|X for y,e in adj[N-free.bit_count()] if free>>y&1 for X in gen(free^(1<<y)))
    P=gen((1<<N)-1)
    gen.cache_clear()
    return P

def stats(P,E,n):
    out=Counter()
    wire=[{e for e,t in enumerate(E) if t[4]==i}for i in range(n)]
    for M in P:
        active=[e for e in range(len(E))if M>>e&1]
        c=sum(E[e][2] for e in active)
        d=sum(E[e][3] for e in active)
        out[c,d]+=1
        if c==1:assert d in (-1,0)
        if c==1 and d==0:assert any(H<=set(active)for H in wire)
        assert (3*c+d==3)==(c==1 and d==0)
    assert out[1,0]==n
    return out

def expand(N,E):
    physical=[];patterns=[]
    for x,y,w in E:
        assert w>=0
        t=max(0,w-1)
        a=x
        start=len(physical)
        for i in range(t):
            physical.append((a,N,1))
            physical.append((N,N,0))
            a=N;N+=1
        physical.append((a,y,int(w>0)))
        patterns.append((range(start+1,len(physical),2),range(start,len(physical),2)))
    return N,physical,patterns

def check(n,b,linked):
    s,arcs=net(n)
    D=b*s+1;T=b*(1<<b)
    W=([3] if b==1 else [D*(T+(1<<i))for i in range(b)])
    r=sum(W)
    E=[(s*i+x,s*i+y,W[i]*z+w)for i in range(b)for x,y,z,w,label in arcs]
    if linked:
        ids=[i for i,e in enumerate(arcs)if e[-1]==n-1]
        for i in range(b-1):
            u=len(arcs)*i+ids[0]
            v=len(arcs)*(i+1)+ids[1]
            x,y,a=E[u];z,h,c=E[v]
            E[u]=(x,h,a);E[v]=(z,y,c)
    P=all_pm(s*b,E)
    N,phys,patterns=expand(s*b,E)
    adj=[set()for _ in range(2*N)]
    for e,(x,y,red) in enumerate(phys):
        adj[x].add(N+y);adj[N+y].add(x)
    assert sum(map(len,adj))==2*len(phys) and max(map(len,adj))==3
    Q=[0];V={0}
    for x in Q:
        for y in adj[x]-V:Q.append(y);V.add(y)
    assert (len(V)==2*N)==(b==1 or linked)
    good=[]
    for M in P:
        if sum(w for e,(x,y,w)in enumerate(E)if M>>e&1)!=r:continue
        # The two path completions are forced by the internal degree-two points.
        A=[-1]*(2*N);price=0
        for e,Y in enumerate(patterns):
            for p in Y[(M>>e)&1]:
                x,y,w=phys[p];price+=w
                assert A[x]==A[N+y]==-1
                A[x]=A[N+y]=p
        assert price==r and min(A)>=0
        good.append(A)
    assert len(good)==((n-1)**b+1 if linked else n**b)
    assert set().union(*map(set,good))==set(range(len(phys)))
    # Pair-test coordinates induce cap 2 per copy.
    for i in range(b):
        choices=[]
        for A in good:
            used=[j for j,(x,y,z,w,label)in enumerate(arcs)
                  if A[i*s+x] in patterns[i*len(arcs)+j][1] and label>=0]
            assert len(used)==n-1 and len({arcs[j][-1]for j in used})==1
            choices.append(arcs[used[0]][-1])
        for a,d,e in combinations(range(len(good)),3):
            if len({choices[a],choices[d],choices[e]})==3:
                assert any(len({good[t][i*s+x]for t in (a,d,e)})==3 for x in range(s))
    value=L(good)if len(good)<=18 else None
    if value is not None:
        expect=(2-Fraction(1,2**((n-1)//2)))**b
        assert value<=expect
        if not linked:assert value==expect
    print('n,b,linked',n,b,linked,'vertices,edges,r',2*N,len(phys),r,
          'PM,target,tree',len(P),len(good),value,flush=True)
if __name__=='__main__':
    for n in range(3,8):
        rows=pair_rows(n)
        assert L(rows)==2-Fraction(1,2**((n-1)//2))
        if n<=6:
            N,E=net(n)
            print('raw',n,stats(all_pm(N,E),E,n))
            check(n,1,False)
    for n,b in [(3,2),(4,2),(3,3)]:
        for linked in [False,True]:check(n,b,linked)

