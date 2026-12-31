"""Check the priority/counting arguments independently. No import of the solver."""
from collections import Counter
from itertools import combinations
from random import Random

rnd = Random(146)
counts = Counter()
def rank(rows):
    piv = {}
    for r in rows:
        while r:
            j = r & -r
            if j not in piv:
                piv[j] = r
                break
            r ^= piv[j]
    return len(piv)

def components(adj, U):
    U = set(U)
    out = []
    while U:
        todo = [U.pop()]
        for u in todo:
            nxt = adj[u] & U
            todo.extend(nxt)
            U -= nxt
        out.append(set(todo))
    return out

def direct_rho(edges):
    # Extend independent incidence columns. Zero reductions give cycle basis.
    piv = {}
    cyc = []
    for j,(x,y) in enumerate(edges):
        v,f = (1<<x) ^ (1<<y), 1<<j
        while v:
            h = v & -v
            if h not in piv:
                piv[h] = v,f
                break
            v ^= piv[h][0]
            f ^= piv[h][1]
        if not v:
            cyc.append(f)
    return rank(sum(((x & y).bit_count() & 1)<<j for j,y in enumerate(cyc))
                for x in cyc)

def check(n,edges,full):
    adj = [set() for _ in range(n)]
    for x,y in edges:
        assert x!=y and x not in adj[y]
        adj[x].add(y)
        adj[y].add(x)
    d = [len(A) for A in adj]
    if any(0<v<3 for v in d): return
    V = {v for v in range(n) if d[v]}
    c = len(components(adj,V))
    H = {v for v in V if d[v]>=24}
    K = V-H
    D = sum(d[v] for v in H)
    b = sum(len(adj[v]&H) for v in K)
    E = [(x,y) for x,y in edges if x in K and y in K]
    T = sum(y in adj[x] and z in adj[x] and z in adj[y] for x,y,z in combinations(K,3))
    comps = components(adj,K)
    a = len(comps)
    L = [sum(1<<v for v in adj[u]) ^ ((d[u]&1)<<u) for u in range(n)]
    rho = direct_rho(edges)
    assert rho == len(edges)-2*len(V)+2*c+rank(L)
    assert 3*a <= 3*(c+rho)+b
    assert T <= 66*rho
    for S in comps:
        boundary = sum(len(adj[v]&H) for v in S)
        if boundary in (1,2):
            counts['small_boundary'] += 1
            assert direct_rho([(x,y) for x,y in E if x in S]) >= 1
    counts['graphs'] += 1
    parent = {}
    def choose(candidates):
        return candidates if full else [rnd.choice(sorted(candidates))]
    def rec(i,marked,rows,batch):
        if i==a:
            counts['orders'] += 1
            u = {v:d[v]-3 for v in K}
            S12=S22=spare=forced=tri=deg2=0
            for j,(tp,v,new) in enumerate(rows):
                if tp==0: continue
                u[v] = d[v]-1-len(new)
                assert u[v]>=-int(batch[v]<j and rows[batch[v]][0]==0)
                if tp==1 or tp==2 and len(new)==1:
                    assert u[v]>0
                    S12+=1
                if tp==2 and len(new)==2:
                    S22+=1
                    w, = new-{v}
                    old={x for x in K if batch[x]<j}
                    X=adj[v]&old
                    assert len(X)==2 and all(len(adj[x]&old)==1 for x in X)
                    if any((adj[x]&K)-old-new for x in X):
                        assert rows[j+1][0]==1
                        forced+=1
                    elif adj[w]&X:
                        tri+=1
                    else:
                        assert all(len(adj[x]&K)==2 and adj[x]&H for x in X)
                        deg2+=1
            U=sum(max(0,z) for z in u.values())
            assert 2*rho>=D-4*len(H)+sum(u.values())-a+4*c
            assert 24*rho>=D+6*U+12*c
            assert S12<=U and forced<=U and tri<=T and deg2<=b
            counts.update(force=forced,tri=tri,degtwo=deg2)
            pref=extra=twonew=base=0
            for x,y in E:
                if batch[x]>batch[y]: x,y=y,x
                tp,v,new=rows[batch[y]]
                if tp in (1,2): pref+=1
                elif tp!=3: raise AssertionError("edge with two root endpoints")
                elif batch[x]==batch[y]:
                    assert v in adj[x]&adj[y]
                    twonew+=1
                elif x==v: base+=1
                else:
                    extra+=1
                    assert u[y]>=1 and d[y]>=4
            assert pref<=529*(S12+S22) and twonew<=T and base<=len(K) and extra<=22*U
            counts['extra']+=extra
            assert len(E)<=len(K)+529*(2*U+3*T+b)+T+22*U
            assert 2*len(E)>=3*len(K)-b
            return
        S = comps[i]
        if marked==S:
            rec(i+1,set(),rows,batch)
            return
        if not marked:
            tp=0
            cand=S
        else:
            cand={x for x in marked if len(adj[x]&marked)>=2 and adj[x]&(S-marked)}
            tp=1
            if not cand:
                cand={x for x in S-marked if d[x]==3 and len(adj[x]&marked)>=2}
                tp=2
            if not cand:
                cand={x for x in marked if adj[x]&(S-marked)}
                tp=3
        assert cand
        for v in choose(cand):
            new={v} if tp==0 else {x for x in S-marked if L[v]>>x&1}
            assert new and len(components(adj,marked|new))==1
            if tp==2: assert v in new and len(new)<=2
            rec(i,marked|new,rows+[(tp,v,new)],batch|{x:len(rows) for x in new})
    rec(0,set(),[],{})

def main():
    for n in range(7):
        e=list(combinations(range(n),2))
        for mask in range(1<<len(e)):
            check(n,[x for i,x in enumerate(e) if mask>>i&1],True)
    print('all min-degree graphs plus isolates through n=6',counts,flush=True)
    for extra in [[],[(1,4)],[(1,5)]]:
        E=[(0,1),(0,2),(1,3),(2,3),(3,4)]+extra
        h=6
        for x in range(h):
            r=sum(x in e for e in E)
            if r:E.extend((x,y) for y in range(h,h+3-r))
        E.extend(combinations(range(h,h+25),2))
        check(h+25,E,True)
    for b in (1,2):
        check(29,list(combinations(range(4),2))+list(combinations(range(4,29),2))+[(j,j+4) for j in range(b)],True)
    for t in range(160):
        n=rnd.randrange(9,38)
        h=rnd.choice([0,1,2,4]) if n>=25 else 0
        E=set((x,y) for x,y in combinations(range(n),2) if x<h or rnd.random()<.09)
        for x in range(n):
            while sum(x in e for e in E)<3:
                y=rnd.randrange(n)
                if x!=y:E.add(tuple(sorted([x,y])))
        check(n,sorted(E),False)
    print('cumulative',counts)
    assert min(counts[k] for k in ('force','tri','degtwo','extra','small_boundary'))>0
if __name__=='__main__':
    main()
