"""Small graph stress test for fault-preserving cuts and recursive vector lists.
Only standard library. Integer capacities (parallel arcs kept distinct by id).
"""
from itertools import combinations
from collections import Counter
from random import Random
from fractions import Fraction
rng=Random(9901)
stats=Counter()

def actual(n,E,start,deleted=frozenset()):
    R=set(start)-deleted
    todo=list(R)
    for i in todo:
        for a,b in E:
            if a==i and b not in R and b not in deleted:
                R.add(b);todo.append(b)
    return R

def largest(n,E,S,t):
    # No super-source: BFS starts in all of S.
    flow=set()
    while True:
        resid=[(j,i) if k in flow else (i,j) for k,(i,j) in E.items()]
        keys=list(E)
        hit=set(S)
        queue=list(S)
        pred={}
        for x in queue:
            for k,(u,v) in zip(keys,resid):
                if u==x and v not in hit:
                    hit.add(v);queue.append(v)
                    pred[v]=(k,x)
        if t not in hit:break
        v=t
        while v not in S:
            k,v=pred[v]
            flow.symmetric_difference_update({k})
    R=actual(n,[(v,u) for u,v in resid],{t})
    U=set(range(n))-R
    cut={k for k,(u,v) in E.items() if u in U and v not in U}
    assert S<=U and t not in U
    if n<=7:
        opts=set(range(n))-S-{t}
        for j in range(len(opts)+1):
            for T in combinations(opts,j):
                shore=S|set(T)
                w=sum(u in shore and v not in shore for u,v in E.values())
                assert w>len(cut) or w==len(cut) and shore<=U
    return U,cut

def list1(n,arcs,root,locations,b,candidates):
    t=2*n
    base=[(2*u,2*u+1) for u in range(n)]+[(2*x+1,2*y) for x,y in arcs]
    def mark(E):
        found=set()
        def visit(S,E,budget,previous):
            if t in S or budget<0:return
            U,cut=largest(t+1,E,S,t)
            if len(cut)>budget or not cut:return
            m=2*budget-len(cut)
            assert m<previous
            stats["cut calls"]+=1
            e=min(cut)
            if E[e][1]==t:
                found.add(e)
            visit(U,{k:v for k,v in E.items() if k!=e},budget-1,m)
            visit(U|{E[e][1]},E,budget,m)
        visit({2*root},E,b+1,2*(b+1)+1)
        return found
    ids=set(candidates)
    # Continue deleting beyond the stated size bound to exercise the proof.
    while True:
        E={-i-1:x for i,x in enumerate(base)}
        E.update({i:(2*locations[i]+1,t) for i in ids})
        keep=mark(E)
        assert keep<=ids and len(keep)<=2**(2*b+4)
        if ids==keep:break
        ids.remove(min(ids-keep));stats["removed"]+=1
    return sorted(ids)

def basis(ids,values):
    piv={}
    keep=[]
    for index in ids:
        row=list(map(Fraction,values[index]))
        for i,u in enumerate(row):
            if not u:continue
            if i in piv:
                row[:]=[x-u*y for x,y in zip(row,piv[i])]
            else:
                piv[i]=[x/u for x in row]
                keep.append(index)
                break
    return keep

def test(n,arcs,root,loc,b,values):
    ids=list(range(len(loc)))
    def recurse(W):
        todo=[j for j in ids if len(basis(W+[j],values))>len(W)]
        if not todo:return set()
        stats["list calls"]+=1
        a=list1(n,arcs,root,loc,b,todo)
        out=set(a)
        for k in range(1,len(a)+1):
            for add in combinations(a,k):
                nxt=basis(W+list(add),values)
                assert len(nxt)>len(W)
                out.update(recurse(nxt))
        return out
    chosen=recurse([])
    stats["not chosen"]+=len(ids)-len(chosen)
    for k in range(b+1):
        for D in combinations(range(n),k):
            reached=actual(n,arcs,{root},set(D))
            active={j for j in ids if loc[j] in reached}
            assert len(basis(active,values))==len(basis(active&chosen,values))
            stats["fault sets"]+=1
    stats["instances"]+=1

if __name__=="__main__":
    for j in range(180):
        n=rng.randrange(2,9)
        E=[(i,k) for i in range(n) for k in range(n) if i!=k and rng.random()<.3]
        if E:E+=[rng.choice(E)]
        root=rng.randrange(n)
        loc=[rng.randrange(n) for _ in range(rng.randrange(2,8))]
        dim=1+j%3
        values=[tuple(rng.randrange(-2,3) for _ in range(dim)) for _ in loc]
        test(n,E,root,loc,j%3,values)
    print(stats)

