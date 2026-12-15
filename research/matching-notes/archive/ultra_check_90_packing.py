"""Round 90. Linkages by simple path lists and arc masks, without max flow."""
from itertools import combinations
from collections import Counter, defaultdict
from random import Random

stats=Counter()
rng=Random(901026)


def subsets(xs):
    for k in range(len(xs)+1):
        yield from combinations(xs,k)


def network(n,arcs,demands,point):
    if point:
        edges=[(v,v+n) for v in range(n)]+[(v+n,w) for v,w in arcs]
    else:
        edges=arcs[:]
    S=[2*n+2*i for i in range(len(demands))]
    T=[s+1 for s in S]
    for i,(s,t) in enumerate(demands):
        edges.extend([(S[i],s),(t+n*int(point),T[i])])
    return edges,S,T


def adjacency(E):
    A=defaultdict(list)
    for e,(u,v) in enumerate(E):
        A[u].append((e,v))
    return A


def reach(A,x):
    out={x}
    q=[x]
    for u in q:
        for _,v in A[u]:
            if v not in out:
                q.append(v)
                out.add(v)
    return out


def paths(A,s,t):
    def rec(u,seen,trail):
        if u==t:
            yield trail
        else:
            for e,v in A[u]:
                if v not in seen:
                    yield from rec(v,seen|{v},trail+(e,))
    return [(sum(1<<e for e in p),p) for p in rec(s,{s},())]


def routes(E,S,T,ext):
    adj=adjacency(E)
    return {(i,j):paths(adj,S[i],T[j]) for i in ext for j in ext}


def linkages(rr,ext):
    # Keep one realization of every feasible ordered pair of terminal sets.
    table={((),()):()}
    def rec(U,V,used,chosen):
        if not U:
            return chosen
        for i,j in enumerate(V):
            for mask,p in rr[U[0],j]:
                if mask&used:
                    continue
                found=rec(U[1:],V[:i]+V[i+1:],used|mask,chosen+(p,))
                if found:
                    return found
        return None
    for U in subsets(ext):
        if U:
            for V in combinations(ext,len(U)):
                P=rec(U,V,0,())
                if P:
                    table[U,V]=P
    return table


def rank(tab,X):
    xs=set(X)
    return max(len(U) for U,V in tab if xs.issuperset(U) and xs.issuperset(V))


def calculate(E,S,T,A,fixed,ext):
    used={e for p in fixed for e in p}
    R=[(v,u) if e in used else (u,v) for e,(u,v) in enumerate(E)]
    adj=adjacency(R)
    Q=[[E[p[0]][0]]+[E[e][1] for e in p] for p in fixed]
    head={i:reach(adj,S[i]) for i in ext}
    tail={v:reach(adj,v) for q in Q for v in q}
    free=[i for i in ext if T[i] not in head[i]]
    I={}
    for i in free:
        intervals=[]
        for q in Q:
            left=max([0]+[j for j,v in enumerate(q) if v in head[i]])
            right=min([len(q)-1]+[j for j,v in enumerate(q) if T[i] in tail[v]])
            assert left<right
            intervals.append((left+1,right))
        I[i]=tuple(intervals)
    return R,Q,I,head


def grouped(fixed,I):
    keys={i:[] for i in I}
    for a in range(len(fixed)):
        pts=[]
        for i in sorted(I,key=lambda i:I[i][a][1]):
            l,u=I[i][a]
            if not pts or l>pts[-1]:
                pts.append(u)
        for i in I:
            l,u=I[i][a]
            keys[i].append(next(x for x in pts if l<=x<=u))
    blocks=defaultdict(list)
    for i,key in keys.items():
        blocks[tuple(key)].append(i)
    naive={p[0] for p in fixed}
    corrected=naive.copy()
    for key,G in blocks.items():
        for a,p in enumerate(fixed):
            naive.add(p[key[a]-1])
            corrected.add(p[max(I[i][a][0] for i in G)-1])
    return blocks,naive,corrected


def test(n,arcs,demands,point):
    E,S,T=network(n,arcs,demands,point)
    ids=tuple(range(len(S)))
    rr=routes(E,S,T,ids)
    table=linkages(rr,ids)
    stats["networks"]+=1
    for A in subsets(ids):
        if not A or (A,A) not in table:
            continue
        ext=tuple(x for x in ids if x not in A)
        if not ext:
            continue
        fixed=table[A,A]
        R,Q,I,head=calculate(E,S,T,A,fixed,ext)
        rtable=linkages(routes(R,S,T,ext),ext)
        stats["residuals"]+=1
        stats["intersecting old paths"]+=int(len(set().union(*Q))<sum(len(q) for q in Q))
        for U in subsets(ext):
            for V in combinations(ext,len(U)):
                old=(tuple(sorted(A+U)),tuple(sorted(A+V)))
                assert ((U,V) in rtable)==(old in table)
                stats["extension tests"]+=1
            p,q=rank(table,U),rank(rtable,U)
            assert abs(p-q)<=len(A)
            stats["rank tests"]+=1
            if U and p-q==len(A):
                stats["original larger tight"]+=1
            if U and q-p==len(A):
                stats["residual larger tight"]+=1
        for a in range(len(A)):
            for i,j in combinations(I,2):
                if I[i][a][0]>I[j][a][0]:
                    i,j=j,i
                if I[i][a][1]<I[j][a][0]:
                    assert T[i] in head[j]
                    stats["ordered pairs"]+=1
        for G in subsets(tuple(I)):
            if not G:
                continue
            L=[max(I[i][a][0] for i in G) for a in range(len(A))]
            if any(any(I[i][a][1]<j for a,j in enumerate(L)) for i in G):
                continue
            cut=sum(1<<p[j-1] for p,j in zip(fixed,L))
            for i in G:
                assert all(mask & cut for mask,_ in rr[i,i])
            stats["box groups"]+=1
            if any(rr[i,j] and not all(mask & cut for mask,_ in rr[i,j])
                   for i in G for j in G):
                stats["box with surviving cross"]+=1


def trap(point):
    # a0,...,a4 numbered 0 to 4, b0,...,b4 numbered 5 to 9.
    arcs=[(i,i+1) for i in (0,1,2,3,5,6,7,8)]+[(3,8)]
    D=[(0,4),(5,9),(0,1),(5,6),(2,9)]
    E,S,T=network(10,arcs,D,point)
    ids=tuple(range(5))
    rr=routes(E,S,T,ids)
    fixed=tuple(rr[i,i][0][1] for i in range(2))
    R,Q,I,head=calculate(E,S,T,(0,1),fixed,(2,3,4))
    assert sorted(I)==[2,3,4]
    blocks,naive,corrected=grouped(fixed,I)
    assert all(all(mask & sum(1<<e for e in corrected) for mask,_ in rr[i,i]) for i in ids)
    missed=[i for i in ids if any(not mask & sum(1<<e for e in naive) for mask,_ in rr[i,i])]
    assert missed==[4]
    assert all(not {v%10 for v in E[e] if v<20} & {2,3,8,9} for e in naive)
    print("vertex" if point else "arc", "intervals",I,"blocks",dict(blocks))
    for mode,cut in (("raw",naive),("corrected",corrected)):
        print(mode,sorted(E[e] for e in cut))


def stale(point):
    # a,b use the arc 6->7 for their own route. c permits b,c to exchange targets.
    E,S,T=network(8,[(0,6),(1,6),(6,7),(7,3),(7,4),(2,5),(1,5),(2,4)],
                  [(0,3),(1,4),(2,5)],point)
    ids=(0,1,2)
    tab=linkages(routes(E,S,T,ids),ids)
    assert ((0,1),(0,1)) not in tab
    assert ((0,2),(0,2)) in tab
    assert (ids,ids) in tab


def residual_checks():
    # A retained single red step on the directed triangle. Its complement
    # has rank one originally, and rank two after reversing A.
    E,S,T=network(3,[(0,1),(1,2),(2,0)],[(0,1),(1,2),(2,0)],True)
    ids=(0,1,2)
    rr=routes(E,S,T,ids)
    X=(1,2)
    tab=linkages(rr,ids)
    R,Q,I,head=calculate(E,S,T,(0,),(rr[0,0][0][1],),X)
    assert rank(tab,X)==1 and rank(linkages(routes(R,S,T,X),X),X)==2
    # A common interval can hit all own paths while missing a cross path.
    for point in (False,True):
        E,S,T=network(8,[(0,6),(1,6),(2,6),(6,7),(7,3),(7,4),(7,5),(1,5)],
                      [(0,3),(1,4),(2,5)],point)
        rr=routes(E,S,T,ids)
        fixed=(rr[0,0][0][1],)
        R,Q,I,head=calculate(E,S,T,(0,),fixed,X)
        assert I[1]==I[2]
        cut=1 << fixed[0][I[1][0][0]-1]
        assert all(mask&cut for j in X for mask,_ in rr[j,j])
        assert any(not mask&cut for mask,_ in rr[1,2])
        assert rank(linkages(rr,ids),X)==2 and rank(linkages(routes(R,S,T,X),X),X)==1
    print("rank gaps and surviving cross path verified")


if __name__=="__main__":
    residual_checks()
    for point in (False,True):
        trap(point)
        stale(point)
    for sample in range(300):
        n=4+sample%2
        rate=rng.uniform(.18,.63)
        arcs=[(i,j) for i in range(n) for j in range(n) if i!=j and rng.random()<rate]
        if arcs and sample%5==0:
            arcs.append(rng.choice(arcs))
        pairs=[(rng.randrange(n),rng.randrange(n)) for _ in range(5)]
        for point in (False,True):
            test(n,arcs,pairs,point)
    print(dict(stats))

