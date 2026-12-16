"""Finite checks for the four-port cell and planar substitution in conflicts.md."""
from itertools import combinations
from collections import defaultdict
from leading import solve, _compress, _prune
from conflicts import longer_moves, propagate
from test_leading import all_pm
from test_conflicts import block, prices, ranks

PORT = (0,13,1,15)
MASK = {None:205069427, 3:204807289, 4:202939426}


def cell(colour, change=None):
    return [(u,v,colour ^ (i==change)) for i,(u,v,_) in enumerate(block(8))]


def check_structure(n, es, cuts=True):
    adj=[set() for _ in range(n)]
    for a,b,_ in es:
        assert a!=b and b not in adj[a]
        adj[a].add(b)
        adj[b].add(a)
    assert min(map(len,adj)) >= 3 and max(map(len,adj)) <= 4
    links=[tuple(sorted(pair)) for ns in adj for pair in combinations(ns,2)]
    assert len(set(links))==len(links)
    if cuts:
        for pair in combinations(range(n),2):
            todo=[min(set(range(n))-set(pair))]
            seen=set(pair)
            while todo:
                u=todo.pop()
                if u not in seen:
                    seen.add(u)
                    todo.extend(adj[u]-seen)
            assert len(seen)==n


def local(change):
    es=cell(0,change)+[(v,16+i,0) for i,v in enumerate(PORT)]
    _,e,p,inc,_,ban,_,_=_prune(20,es,prices(8,1)+[0]*4,4)
    # Ignore all colour counts and omit constraints at the four outside tips.
    clauses=longer_moves(e,p,inc,6)
    info=propagate(inc[:16],ban,clauses)
    a,k=_compress(e,inc[:16],[],ban,0)
    assert not k and a==MASK[change]
    return dict(info,mask=a,rules=len(clauses))


def assemble(t, joins, changes=()):
    es=[]
    cost=[]
    ends=[]
    for i in range(t):
        a=i*16
        z=changes[i] if changes else None
        es.extend((a+u,a+v,w) for u,v,w in cell(int(i<t//2),z))
        cost.extend(prices(8,1))
    for i,p,j,q,w in joins:
        x,y=16*i+PORT[p],16*j+PORT[q]
        es.append((min(x,y),max(x,y),w))
        ends.extend(((i,p),(j,q)))
        cost.append(0)
    assert sorted(ends)==[(i,p) for i in range(t) for p in range(4)]
    return es,cost


def dipole():
    es,cost=assemble(2,[(0,i,1,3-i,i%2) for i in range(4)],[3,4])
    check_structure(32,es)
    spectrum=defaultdict(int)
    for pm in all_pm(32,es):
        spectrum[sum(es[i][2] for i in pm)]+=1
    for r in range(17):
        o=solve(32,es,r,price=cost,cycle_width=6,rank_cap=0)
        assert o['rank']==0
        assert o['answer']==('yes' if r in spectrum else 'no')
    return dict(counts=sorted(spectrum.items()),total=sum(spectrum.values()),targets=17)


def cylinder(m,b):
    assert m>=4 and m%2==0 and b>=2
    joins=[]
    for i in range(b):
        for j in range(m):
            a=i*m+j
            right=i*m+(j+1)%m
            joins.append((a,1,right,3,(i+j)%2))
            if i+1<b:
                joins.append((a,2,a+m,0,0))
            if j%2==0:
                if not i:
                    joins.append((a,0,right,0,1))
                if i+1==b:
                    joins.append((a,2,right,2,0))
    es,cost=assemble(m*b,joins)
    n=16*m*b
    check_structure(n,es,n<=128)
    answer=ranks(n,es,cost,4*m*b,6)
    assert answer['before']>=2*m*b and answer['after']==0
    return answer


def run(kind, x=0, y=0):
    if kind=='cells':
        check_structure(16,block(8))
        return [local(c) for c in (None,3,4)]
    if kind=='dipole':
        return dipole()
    if kind=='cylinder':
        return cylinder(x,y)
    raise ValueError(kind)


if __name__=='__main__':
    import sys,json
    print(json.dumps(run(sys.argv[1],*map(int,sys.argv[2:]))))
