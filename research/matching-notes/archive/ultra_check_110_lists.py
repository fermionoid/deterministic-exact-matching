"""Independent validator for formal lists. No use of grammar or its internals."""
from collections import Counter
from itertools import combinations
from random import Random
from math import inf
from interval_savings import solve

BIG=1<<20000
VERY=1<<4096
rng=Random(7034511)
stats=Counter()
def valid(n,rows,guard):
    if not rows or sum(r[4] for r in rows)%2!=1:
        return
    if not guard and sum(r[5] for r in rows)>1:
        return
    res=0
    for side,u,v,w,t,b in rows:
        if res&b:return
        res|=b
    seq=sorted(v for r in rows for v in r[1:3])
    if any((x-y)%2==0 for x,y in zip(seq,seq[1:]+seq[:1])):return
    m=len(rows)
    pairs=[tuple(sorted(r[1:3])) for r in rows]
    graph=[set() for _ in rows]
    for i,j in combinations(range(m),2):
        x,y=pairs[i]
        a,b=pairs[j]
        if (x<a<y)!=(x<b<y):
            graph[i].add(j)
            graph[j].add(i)
    def component(t,cut):
        found={t}
        todo=[t]
        while todo:
            u=todo.pop()
            for v in graph[u]-{cut}-found:
                todo.append(v)
                found.add(v)
        return found
    if sum(map(len,graph))!=2*m-2 or len(component(0,-1))<m:return
    cand=[]
    for h in range(m):
        x,y=pairs[h]
        ns=sorted(graph[h],key=lambda j:next(q for q in pairs[j] if x<q<y))
        for a,b in zip(ns,ns[1:]):
            D=component(a,h)|component(b,h)
            if sum(rows[i][4] for i in D)%2:
                cand.append((sum(rows[i][3] for i in D),h,D))
    lam=max((c for c,h,D in cand),default=-inf)
    W=sum(r[3] for r in rows)
    if not guard:
        if lam<0:return W
        return
    if lam<0:return
    interior={i for i in range(m) if rows[i][0]==1}
    points={v for i in interior for v in pairs[i]}
    for c,h,D in cand:
        if c!=lam or h in interior or not D<=interior:continue
        for v in pairs[h]:
            S=points|{v}
            jumps=sum((u in S)!=(z in S) for u,z in zip(seq,seq[1:]+seq[:1]))
            if jumps==2:return W
    return

def check(n,A,B=None,expect='brute'):
    guard=B is not None
    data=[(0,)+x for x in A]+[(1,)+x for x in (B or [])]
    if expect=='brute':
        best=None
        def scan(i,ends,rows):
            nonlocal best
            if i==len(data):
                v=valid(n,rows,guard)
                if v is not None and (best is None or v<best):best=v
                return
            scan(i+1,ends,rows)
            a=set(data[i][1:3])
            if not ends&a:scan(i+1,ends|a,rows+[data[i]])
        scan(0,set(),[])
    else:best=expect
    result=solve(n,A,B)
    stats[guard,result is not None]+=1
    assert (result is None)==(best is None)
    if result is not None:
        value,witness=result
        assert value==best
        assert all(s in (0,1) and 0<=j<len((A,B)[s]) for s,j in witness)
        chosen=[(s,)+(A,B)[s][j] for s,j in witness]
        assert valid(n,chosen,guard)==value
        if guard and any(r[5] for r in chosen):stats['positive-mask']+=1
    return best

def structured(k):
    # Add leaves around arbitrarily chosen endpoints, then rotate and reflect.
    cyc=[0,0]
    for i in range(1,k):
        j=rng.randrange(len(cyc))
        cyc[j:j+1]=[i,cyc[j],i]
    j=rng.randrange(len(cyc))
    cyc=cyc[j:]+cyc[:j]
    if rng.randrange(2):cyc.reverse()
    n=2*k
    A=[]
    for i in range(k):
        u,v=[j for j in range(n) if cyc[j]==i]
        if rng.randrange(2):u,v=v,u
        A.append((u,v))
    return n,A

def tests():
    check(2,[],None)
    check(2,[(0,1,-BIG,1,1)],expect=-BIG)
    check(2,[(0,1,BIG,1,0)],[],None)
    check(VERY+10,[(VERY+9,0,BIG,1,0)],expect=BIG)
    check(VERY+10,[(VERY+8,0,BIG,1,0)],expect=None)
    # Exactly zero deletion price. Two distinct high-order bit positions.
    h=[(0,3,17,0,0)]
    A=[(1,5,BIG,0,1<<300),(2,4,-BIG,1,1<<501)]
    check(6,h,A,17)
    check(6,h,[A[0],(2,4,-BIG,1,1<<300)],None)
    check(6,h+[(u,v,w,t,0) for u,v,w,t,b in A],None,None)
    neg=h+[(1,5,BIG,0,1),(2,4,-BIG-1,1,0)]
    check(6,neg,None,16)
    check(6,neg[:-1]+[(2,4,-BIG-1,1,1)],None,None)
    # Same endpoints, price/label ties and a cheaper incompatible choice.
    check(6,h,A+[(5,1,BIG-4,0,1<<501),(1,5,BIG,0,1<<200)],17)
    # Rooting the 4-path at a leaf makes both deletions parent pairs.
    path=[(0,2,0,1,0),(1,4,0,0,0),(3,6,0,0,0),(5,7,0,0,0)]
    check(8,path,None,None)
    check(8,path,path,0)
    # The higher option is needed for the optimum of a raw guarded list.
    dup=[(1,5,-1,1,1),(1,5,1,1,1),(2,4,0,0,0)]
    check(6,h,dup,18)
    check(6,h,[dup[0],dup[2]],None)
    for j in range(800):
        n,base=structured(rng.randrange(1,8))
        if j%2:
            for _ in range(j%4):
                base.append(tuple(rng.sample(range(n),2)))
        if j%3==1:base.extend(rng.choices(base,k=2))
        def cost():
            return rng.choice([-2,-1,0,0,0,1,2]+([BIG,-BIG,BIG-1,1-BIG] if j%13==0 else []))
        A=[(x,y,cost(),rng.randrange(2),0) for x,y in base]
        B=[(x,y,cost(),rng.randrange(2),rng.choice([0,0,0,1,2,3,4,8])) for x,y in base]
        U=[(x,y,w,t,rng.randrange(4)==0) for x,y,w,t,_ in A]
        # Monotone sparse relabeling, gaps always odd, including the wrap.
        if j%23==2:
            d=VERY+1
            n*=d
            def stretch(items):return [(x*d,y*d,w,t,r) for x,y,w,t,r in items]
            A,B,U=map(stretch,(A,B,U))
        check(n,U)
        check(n,A,B)
    print("formal",stats)
if __name__=="__main__":
    tests()

