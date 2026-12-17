"""Direct truth by edge-numbered enumeration. Independent of the paper's matching routines."""
from collections import Counter
from itertools import combinations,product
from random import Random
import one_forbidden_hole as paper


def all_pm(V,E):
    adj={v:[] for v in V}
    for i,(u,v,w) in enumerate(E):
        if u in V and v in V:
            adj[u].append((v,i));adj[v].append((u,i))
    def go(live):
        if not live:
            yield frozenset()
            return
        u=min(live,key=lambda v:len(adj[v]))
        for v,e in adj[u]:
            if v in live:
                for a in go(live-{u,v}):yield a|{e}
    return list(go(set(V)))


def near(n,E):
    V=set(range(n))
    return {i:ms for i in range(n) for ms in [all_pm(V-{i},E)] if ms}


def cost(m,E):return sum(E[j][2] for j in m)


def active(D,E):
    T=set(D)
    for u,v,c in E:
        if u in D or v in D:T.update((u,v))
    return T


def check_witness(rows,E,V,b=None):
    for t,m in rows.items():
        assert all(0<=j<len(E) for j in m)
        assert len(m)==len(set(m)) and t==cost(m,E)
        pts=[v for i in m for v in E[i][:2]]
        assert set(pts)<=V and len(pts)==len(set(pts))
        if b is None:assert set(pts)==V
        else:assert len(pts)==len(V)-1 and b in pts


def expected_ends(V,E):
    s=sorted({cost(m,E) for m in all_pm(V,E)})
    return set(s[:2]+s[-2:])


def check(n,E,bs,stat,actual=True,extra=False):
    V=frozenset(range(n))
    M=near(n,E)
    stat['graphs']+=1
    if not M or len(active(M,E))<n:
        if actual:
            try:paper.avoid(n,E,bs[0])
            except ValueError:pass
            else:raise AssertionError(('accepted',n,E))
        stat['rejected']+=1
        return False
    stat['covered']+=1
    stat['factor']+=int(len(M)==n)
    s=paper.Solver(n,E) if actual else None
    labels={h:set(cost(m,E) for m in a) for h,a in M.items()}
    global_set=set().union(*labels.values())
    assert global_set==set(range(min(global_set),max(global_set)+1))
    if extra:
        rows=s.active(V)
        assert set(rows)==global_set
        for w,x in rows.items():assert x in M[s.hole(V,x)] and cost(x,E)==w
    for b in bs:
        stat['queries']+=1
        truth=set().union(*(a for h,a in labels.items() if h!=b))
        if b in labels:
            J=labels[b]
            A,B=min(J),max(J)
            stat['strict']+=int(B>A)
            stat['open']+=int(B>A+1)
            stat['Jgap']+=int(len(J)<B-A+1)
            stat['missA']+=int(A not in truth and A<B)
            stat['missB']+=int(B not in truth and A<B)
            stat['missCoincident']+=int(A==B and A not in truth)
            assert set(range(A+1,B))<=truth,(n,E,b,A,B,truth)
            if A<B:assert A in truth or B in truth,(n,E,b,A,B,truth)
        else:stat['b_unexposable']+=1
        if truth:assert len(truth)>=max(truth)-min(truth)
        if not actual:continue
        rows=s.avoid(V,b)
        assert set(rows)==truth,(n,E,b,truth,rows)
        check_witness(rows,E,V,b)
        stat['tested']+=1
        stat['witnesses']+=len(rows)
        if extra and b in labels:
            Jv=V-{b}
            mid=s.interior(V,b,s.pm(Jv),s.pm(Jv,True))
            assert set(range(A+1,B))<=set(mid)<=truth
            check_witness(mid,E,V,b)
            W=s.ends(Jv)
            assert set(W)==expected_ends(Jv,E)
            check_witness(W,E,Jv)
            for j in {u^v^b for u,v,_ in E if b in (u,v)}:
                L=Jv-{j};U,C=s.split(L)
                frozen=s.ends(C)
                assert set(frozen)==expected_ends(C,E)
                check_witness(frozen,E,C)
                fixed=all_pm(C,E)
                avail=set().union(*[{cost(m,E) for m in all_pm(U-{h},E)} for h in U])
                full={cost(m,E) for h in L for m in all_pm(L-{h},E)}
                assert full=={x+cost(m,E) for m in fixed for x in avail}
                assert avail==set(s.active(U))==set(range(min(avail),max(avail)+1))
                stat['branches']+=1
    return True


def tiny():
    stat=Counter();others=Counter()
    for n in [1,3]:
        pairs=list(combinations(range(n),2))
        for z in product([(),(0,),(1,),(0,1)],repeat=len(pairs)):
            E=[(u,v,w) for (u,v),colors in zip(pairs,z) for w in colors]
            check(n,E,list(range(n)),stat,True,True)
    print('tiny',dict(stat),flush=True)
    n=5
    stat=Counter()
    pairs=list(combinations(range(n),2))
    for z in product([-1,0,1],repeat=10):
        E=[(u,v,w) for (u,v),w in zip(pairs,z) if w>=0]
        # All forbidden points checked combinatorially, all cases also
        # compared against actual avoid for b=0.
        if check(n,E,[0],stat):
            check(n,E,[1,2,3,4],others,False)
    print('all five b=0',dict(stat),flush=True)
    print('other forbidden choices on five (truth only)',dict(others),flush=True)


def hubs():
    R=Random(176074)
    st=Counter()
    for n in [2,4,6,8,10,12]:
        for rep in range(100):
            o,b=R.sample(range(n),2)
            rest=[v for v in range(n) if v!=o]
            d=R.randrange(2)
            E=[]
            if len(rest)>1:
                E.extend((v,rest[(i+1)%len(rest)],R.randrange(2)) for i,v in enumerate(rest))
                E.extend((*R.sample(rest,2),R.randrange(2)) for _ in range(R.randrange(n+1)))
            for v in rest:
                z=R.choice([(),(1,),(0,),(1,0),(d,d)]) if v==b else [d]*R.randint(1,2)
                E.extend((v,o,c) for c in z)
            R.shuffle(E)
            V=set(range(n))
            truth={cost(m,E) for m in all_pm(V,E)}
            rows=paper.hub(n,E,o,b,d)
            check_witness(rows,E,V)
            assert truth==set(rows),(E,o,b,d,truth,rows)
            st['instances']+=1;st['witnesses']+=len(rows)
    print('hub',dict(st),flush=True)


def hub_four():
    C=Counter()
    colors=[(),(0,),(1,),(0,1)]
    for a,b,c in product(colors,repeat=3):
        H=[(u,v,w) for (u,v),seq in zip([(0,1),(0,2),(1,2)],(a,b,c)) for w in seq]
        eligible=len(active(near(3,H),H))==3
        for d,exception,i,j in product([0,1],colors,[1,2],[1,2]):
            E=H+[(3,0,w) for w in exception]+[(1,3,d)]*i+[(3,2,d)]*j
            C['cases']+=1
            if not eligible:
                try:paper.hub(4,E,3,0,d)
                except ValueError:pass
                else:raise AssertionError(('invalid H',E))
                C['rejected']+=1
                continue
            rows=paper.hub(4,E,3,0,d)
            truth={cost(m,E) for m in all_pm(range(4),E)}
            assert set(rows)==truth
            check_witness(rows,E,set(range(4)))
            C['witnesses']+=len(rows)
            C['J absent']+=not c
    print('hub four',dict(C),flush=True)


def randoms():
    R=Random(108581)
    st=Counter()
    for n in [5,7,9,11,13]:
        for rep in range(130):
            E=[]
            if rep%3==0:
                E.extend((i,(i+1)%n,R.randrange(2)) for i in range(n))
            elif rep%3==1:
                E.extend((i,i+1,R.randrange(2)) for i in range(n-1))
            E.extend((*R.sample(range(n),2),R.randrange(2)) for _ in range(R.randrange(2*n+1)))
            R.shuffle(E)
            check(n,E,list(range(n)),st,True,True)
    print('random',dict(st),flush=True)


if __name__=='__main__':
    import sys
    if len(sys.argv)==1 or 'tiny' in sys.argv:tiny()
    if len(sys.argv)==1 or 'random' in sys.argv:randoms()
    if len(sys.argv)==1 or 'hub' in sys.argv:
        hub_four()
        hubs()
