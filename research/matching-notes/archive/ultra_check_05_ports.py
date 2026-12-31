"""Independent finite check of all port graph matchings. Python 3, standard library only."""
from collections import Counter
from itertools import combinations

# i, 5+i, 10+i index respectively the spoke, outer edge and inner edge at i.
E = [(i,5+i) for i in range(5)] + [(i,(i+1)%5) for i in range(5)] + [(5+i,5+(i+2)%5) for i in range(5)]
P = tuple(int(5<=i<10) for i in range(15))
X = tuple(range(5))


def matchings(n,links):
    adj = [[] for i in range(n)]
    for a,b,label in links:
        adj[a].append((b,label))
        adj[b].append((a,label))
    def visit(left):
        if not left:
            yield ()
            return
        pivot=(left & -left).bit_length()-1
        for v,i in adj[pivot]:
            if left & (1<<v):
                for comp in visit(left ^ (1<<pivot) ^ (1<<v)):
                    yield (i,) + comp
    return visit((1<<n)-1)


def lift(n,edges,p,v,b):
    # Keep port identities even when both phases at v equal zero.
    phase=[0 if j//2==v else j%2 for j in range(2*n)]
    arcs=[(2*i+r,2*j+s,k) for k,(i,j) in enumerate(edges)
          for r in (0,1) for s in (0,1)
          if phase[2*i+r]^phase[2*j+s]==p[k]^b]
    return arcs


def components(n,edges,h):
    incident=[[] for _ in range(n)]
    for index in h:
        u,v=edges[index]
        incident[u].append(v)
        incident[v].append(u)
    assert all(len(a)==2 for a in incident)
    remaining=set(range(n))
    lengths=[]
    while remaining:
        stack=[remaining.pop()]
        size=0
        while stack:
            u=stack.pop()
            size+=1
            for v in incident[u]:
                if v in remaining:
                    remaining.remove(v)
                    stack.append(v)
        lengths.append(size)
    return tuple(sorted(lengths))


def check(n,edges,p,c,x,t,all_edges=True):
    def cost(pm):
        return sum(c[i] for i in pm)
    def parity(pm):
        return sum(p[i] for i in pm)%2
    assert all(w>=0 for w in c) and cost(x)==0
    assert len(set(tuple(sorted(pair)) for pair in edges))==len(edges)
    assert all(u!=v for u,v in edges)
    ordinary=[tuple(sorted(m)) for m in matchings(n,[(a,b,i) for i,(a,b) in enumerate(edges)])]
    good=[m for m in ordinary if cost(m)<=t]
    assert x in good and all(parity(m)==parity(x) for m in good)
    vals=tuple(min(cost(m) for m in good if e in m) for e in range(len(edges)))
    print('PM costs',sorted(map(cost,ordinary)),'forced minima',vals)
    seen={0}
    for _ in range(n):
        seen |= {u for a,b in edges if a in seen or b in seen for u in (a,b)}
    assert len(seen)==n
    cuts=Counter()
    for k in range(3,n//2+1,2):
        for s in combinations(range(n),k):
            if k*2==n and 0 not in s:
                continue
            boundary={e for e,(a,b) in enumerate(edges) if (a in s)^(b in s)}
            maximum=max(len(boundary.intersection(m)) for m in good)
            assert maximum>=3,('tight cut',s)
            cuts[k,maximum]+=1
    print('nontrivial odd cuts grouped by size and maximum crossings',sorted(cuts.items()))
    stats=Counter()
    types=Counter()
    for v in range(n):
        for b in range(2):
            ports=lift(n,edges,p,v,b)
            h=[tuple(sorted(m)) for m in matchings(n*2,ports)]
            for m in h:
                if cost(m)<=t:
                    parts=components(n,edges,m)
                    assert any(d%2 for d in parts)
                    types[parts]+=1
            for e in [None]+[i for i,(a,u) in enumerate(edges) if v in (a,u) and (all_edges or i not in x)]:
                filt=[m for m in h if e is None or m.count(e)==1]
                assert filt and min(map(cost,filt))<=t,(v,b,e)
                accepted=[m for m in filt if cost(m)<=t]
                key='free' if e is None else 'pin X' if e in x else 'pin non-X'
                stats[key,min(map(cost,filt)),len(accepted),len(set(accepted))]+=1
    print('port stats (type,min cost,#budget PMs,#projections)',sorted(stats.items()))
    print('component lengths of budget projections counted with lifts',types)
    return ordinary,stats


def rotated_table():
    for i in range(5):
        m={i,5+(i+1)%5,5+(i+3)%5,10+(i+1)%5,10+(i+2)%5}
        r={ (i+2)%5,(i+3)%5,5+(i+2)%5,10+i,10+(i+3)%5 }
        q=set(range(15))-m-r
        assert len(m)==len(r)==len(q)==5
        assert sum(P[e] for e in r)==1 and sum(P[e] for e in q)==2
        print('i,M,odd,even',i,sorted(m),sorted(r),sorted(q))
        for cycle in [r,q]:
            assert set(Counter(v for e in cycle for v in E[e]).values())=={2}


if __name__=='__main__':
    rotated_table()
    for cost,t in [(P,3),([int(i>=5) for i in range(15)],6)]:
        ordinary,stats=check(10,E,P,cost,X,t)
        assert len(ordinary)==6 and sum(sum(cost[e] for e in pm)==0 for pm in ordinary)==1
        assert stats=={('free',t,8,2):10, ('free',t,12,3):10, ('pin X',t,8,2):20,
                       ('pin non-X',t,4,1):20, ('pin non-X',t,8,2):20}
