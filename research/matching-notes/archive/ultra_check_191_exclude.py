"""Exclusion for a different order of powers on the same graph (a monotone lower bound)."""
from ultra_check_190_verify import *
from collections import deque
from math import inf

def exclude(order,Z):
    cost=[1<<j for j in order]
    def w(i,c):return cost[3*i+c]
    def value(mask):return sum(price for i,price in enumerate(cost) if mask>>i&1)
    real={key:min(map(value,masks)) for key,masks in Z.items()}
    lo={};up={}
    for a,b in [(-1,-1)]+[(i,j) for i in range(n) for j in range(n)]:
        ub=min(sum(max(w(i,c) for c in range(3) if F[c][i]!=b) for i in range(n) if i!=a),
               sum(max(w(G[c][j],c) for c in range(3) if G[c][j]!=a) for j in range(n) if j!=b))
        r=n-(a>=0)
        for x in range(r+1):
            for y in range(r+1-x):
                h=x,y,r-x-y
                k=(a,b,h)
                lo[k]=real.get(k,inf) if not min(h) else 0
                up[k]=min(ub,real.get(k,inf))
    rows=[];around=defaultdict(list)
    for x in range(n+1):
        for y in range(n+1-x):
            h=x,y,n-x-y
            base=[sub(h,c) for c in range(3)]
            for a in range(n):
                for i in range(n):
                    left=[((a,F[c][i],base[c]),w(i,c)) for c in range(3)]
                    right=[((G[c][i],a,base[c]),w(G[c][i],c)) for c in range(3)]
                    for row in (left,right):
                        if a==i:row.append(((-1,-1,h),0))
                        row=[(k,g) for k,g in row if k in lo]
                        for k,g in row:around[k].append(len(rows))
                        rows.append(row)
    absent={k for k in lo if k[0]<0 and k not in Z and lo[k]<inf}
    print("initial absent unpinned",len(absent))
    q=deque(range(len(rows)));inside=set(q)
    steps=jumps=0
    while q and absent:
        idx=q.popleft();inside.remove(idx)
        steps+=1
        if steps>3000000:break
        s=rows[idx]
        v=sorted((lo[k]+g,k,g) for k,g in s)
        second=v[1][0] if len(v)>1 else inf
        if not v or v[0][0]>=second:continue
        _,k,g=v[0]
        z=second-g
        if z>up[k] and z<inf:jumps+=1;z=inf
        assert z<=real.get(k,inf)
        lo[k]=z
        if z==inf:absent.discard(k)
        for i in around[k]:
            if i not in inside:inside.add(i);q.append(i)
    print('steps, cutoffs, remaining absent',steps,jumps,len(absent))
    assert not absent

if __name__=='__main__':
    graph()
    exclude(list(range(51)),enumerate_real())
