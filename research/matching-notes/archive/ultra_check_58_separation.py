"""Exact test of the artificial-endpoint separator for four internal vertices and two outputs.
No matching rank theorem used in computing minors. Include characteristic 2.
"""
from collections import Counter
from itertools import combinations
from functools import lru_cache

E=[(0,1),(2,3)]+[e for e in combinations(range(6),2) if e not in [(0,1),(2,3),(4,5)]]
ix={e:i for i,e in enumerate(E)}
def add(a,b,sign=1):
    c=Counter(a)
    for t,x in b.items():c[t]+=sign*x
    return {m:x for m,x in c.items() if x}
def mul(a,b):
    c=Counter()
    for s,x in a.items():
        for t,y in b.items():c[tuple(sorted(s+t))]+=x*y
    return {m:x for m,x in c.items() if x}
def entry(i,j):
    if i==j or {i,j}=={4,5}:return {}
    return {(ix[tuple(sorted((i,j)))],):1 if i<j else -1}
# f=Pf U. Entries of f*(-A_U^-1 A_UR) from the 4x4 Pfaffian cofactor formula.
f=add(add(mul(entry(0,1),entry(2,3)),mul(entry(0,2),entry(1,3)),-1),
      mul(entry(0,3),entry(1,2)))
def g(i,j):
    if i>=4:return f if i==j else {}
    val={}
    for k in range(4):
        if k==i:continue
        a,b=sorted(set(range(4))-{i,k})
        sign=(1 if i<k else -1)*(-1)**(i+k+1)
        val=add(val,mul(entry(a,b),entry(k,j)),sign)
    return val
G=[[g(i,j) for j in [4,5]] for i in range(6)]
pairs=list(combinations(range(6),2))
minors=[add(mul(G[i][0],G[j][1]),mul(G[i][1],G[j][0]),-1) for i,j in pairs]
def masks(poly,p):
    return {sum(1<<i for i in set(t)) for t,c in poly.items() if p==0 or c%p}
def bits(mask):
    while mask:
        b=mask&-mask;yield b.bit_length()-1;mask-=b
def inc(a,b):return a&b==a
def run():
    terms=[([masks(u,p)|masks(v,p) for u,v in G],
            [masks(u,p) for u in minors]) for p in [0,2]]
    sets=[list(bits(h)) for h in range(64)]
    pairsets=[[k for k,(i,j) in enumerate(pairs) if h>>i&1 and h>>j&1] for h in range(64)]
    units=[3,12,16,32]
    cuts=[(s.bit_count(),sum(units[i] for i in bits(s))) for s in range(16) if s.bit_count()<=2]
    count=Counter()
    for mask in range(3,1<<len(E),4):
        adj=[0]*6
        for k in bits(mask):
            i,j=E[k];adj[i]|=1<<j;adj[j]|=1<<i
        @lru_cache(None)
        def pm(U):
            if not U:return 1
            i=next(bits(U))
            return sum(pm(U^(1<<i)^(1<<j)) for j in bits(U&adj[i]))
        nonunique=pm(15)>1
        need=[3]*64
        for cost,deleted in cuts:
            U=15&~deleted
            # A new external leaf at i is matched to i; remove i and the leaf.
            active=48&~deleted
            for i in bits(U):
                if any(pm((U^(1<<i))|(1<<j)) for j in bits(48&~deleted)):
                    active|=1<<i
            for H in range(64):
                if not H&active:need[H]=min(need[H],cost)
        ranks=[]
        for rows,dets in terms:
            ok=[any(inc(s,mask) for s in ts) for ts in rows]
            two=[any(inc(s,mask) for s in ts) for ts in dets]
            rank=[2 if any(two[i] for i in pairsets[h]) else int(any(ok[i] for i in sets[h]))
                  for h in range(64)]
            assert all(n<=r for n,r in zip(need,rank))
            ranks.append(rank)
        count['graphs']+=1
        count['cases']+=64
        if nonunique:count['nonunique']+=64
        count['different']+=sum(a!=b for a,b in zip(*ranks))
        for n,r in zip(need,ranks[0]):count[(n,r)]+=1
    print(dict(count))
if __name__=='__main__':run()

