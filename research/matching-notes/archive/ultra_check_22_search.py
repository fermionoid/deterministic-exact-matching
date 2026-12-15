from itertools import combinations
from random import Random
from ultra_check_22_core import Graph,trees,show,bits
from collections import Counter

def make(n,extra,weights=None,offset=0):
    M=n+offset
    F=[(2*i+1,(2*i+2)%(2*n)) for i in range(n)]+extra
    W=weights if weights else [M+1]*n+[1]*len(extra)
    target=(1<<n)-1
    cap=sum(W[:n])
    adj=[[] for _ in range(2*M)]
    for i,(u,v) in enumerate(F):
        adj[u].append((v,i))
        adj[v].append((u,i))
    rows={}
    cover=0
    for s in range(M):
        stack=[(2*s+1,1<<s,0,0)]
        while stack:
            x,occupied,vec,w=stack.pop()
            for y,e in adj[x]:
                d=w+W[e]
                if d>cap:continue
                a=y//2
                if y==2*s:
                    v=vec|1<<e
                    if v==target:continue
                    cover|=v
                    while v:
                        b=v.bit_length()-1
                        if b not in rows:
                            rows[b]=v
                            break
                        v^=rows[b]
                elif a>s and not (occupied>>a)&1:
                    stack.append((y^1,occupied|1<<a,vec|1<<e,d))
    if cover&target!=target:return
    vec=target
    while vec:
        b=vec.bit_length()-1
        if b not in rows:break
        vec^=rows[b]
    if not vec:return
    tag=1<<b
    for b in sorted(rows):
        if bin(tag&rows[b]).count('1')%2:tag|=1<<b
    assert bin(target&tag).count('1')%2
    E=[(2*i,2*i+1,0,0) for i in range(M)]
    E+=[(u,v,W[e],(tag>>e)&1) for e,(u,v) in enumerate(F)]
    return E

def pool(n,ext=0,all_edges=False):
    return [(i,j) for i,j in combinations(range(2*(n+ext)),2) if i//2!=j//2 and not(j-i==1 and j<2*n or i==0 and j==2*n-1) and (all_edges or i%2==j%2)]

def score(E,n,offset=0):
    G=Graph(2*(n+offset),E)
    s=G.status()
    n0,A,B,X,Y,Q,D=s
    assert n==n0
    a,R=trees(Q,D)
    roots=[sum(v>>(n-1) for v in T) for T in R]
    splits=[sum(bool(T[i]>>(l-1)&1 and T[(i+l)%n]>>(n-l-1)&1) for i in range(n) for l in range(1,n)) for T in R]
    G.opts.cache_clear()
    return roots,splits,sum(bin(v).count('1') for v in Q),Q,D

if __name__=='__main__':
    rng=Random(1234)
    for n in range(4,12):
        choices=pool(n)
        h=Counter()
        best=(n,n,n)
        for it in range(40000):
            extra=rng.sample(choices,rng.randint(max(4,n-2),min(len(choices),2*n)))
            e=make(n,extra)
            if e:
                roots,splits,nq,Q,D=score(e,n)
                h[tuple(roots)]+=1
                v=tuple(reversed(roots))
                if v<best:
                    best=v
                    print('best',n,it,roots,splits,nq,extra)
                    if not v[0]:show(Graph(2*n,e));raise SystemExit
        print(n,h.most_common(10),len(h))
