"""Check the private-copy and deletion argument on the lower-bound graphs.
Add actual free two-cycles. This is a modular check of identities, not a proof.
"""
from ultra_check_104_tree import check
from collections import defaultdict,Counter
from functools import lru_cache
from random import Random
rng=Random(104)
p=1000000007
stats=Counter()
def sample():return rng.randrange(2,p-1)

def test(k,principal):
    graph,costs,leaves,P,B=check(k,principal,True)
    V=set(graph)|{w for L in graph.values() for w,c,e in L}
    weights=[sample() for e in costs]
    def val(mon):
        prod=1
        for a,x in mon.items():prod=prod*pow(weights[a],x,p)%p
        return prod
    extra={v:('dummy',v) for v in V}
    x={v:sample() for v in sorted(V)}
    y={v:sample() for v in sorted(V)}
    d={v:(1-x[v]*y[v])%p for v in V}
    assert all(d.values())
    states=[(v,t) for v in V|set(extra.values()) for t in range(k+1)]
    succ=defaultdict(list)
    for v in V:
        for t in range(k+1):
            succ[v,t].append(((extra[v],t),x[v]))
            succ[extra[v],t].append(((v,t),y[v]))
            for w,c,e in graph[v]:
                if t+c<=k:succ[v,t].append(((w,t+c),weights[e]*d[v]%p))
    b=leaves[0]
    start=lambda i:('u',i)
    term=lambda i:('u' if principal else 'd',i)
    for i in leaves[1:]:
        L=defaultdict(int)
        for j,gamma in [(i,1),(b,-val(P[b])*pow(val(P[i]),-1,p)%p if principal else p-1)]:
            for t in range(k+1):
                c=val(B[j,t]) if (j,t) in B else int(principal and t==0)
                L[term(j),t]=gamma*c%p
        @lru_cache(None)
        def f(v,t):
            if t>k:return 0
            return (L[v,t]+sum(weights[e]*f(w,t+c)
                      for w,c,e in graph[v] if t+c<=k))%p
        F={(v,t):f(v,t) for v in V for t in range(k+1)}
        F.update({(extra[v],t):y[v]*f(v,t)%p for v in V for t in range(k+1)})
        T={term(i),term(b)}
        gone=set()
        for state in states:
            v,t=state
            adj=succ[state]
            assert (F[state]-d.get(v,0)*L[state]-sum(w*F[u] for u,w in adj))%p==0
            stats['equations']+=1
            if F[state]:continue
            if v in T or any(F[u] for u,w in adj):
                gone.add(state)
        # Test the leading and highest coefficients in the elimination.
        for v,t in gone:
            if v in T or t or (v,k) in gone:continue
            J=[(F[w,c],F[w,k] if not c else 0,x0) for (w,c),x0 in succ[v,0]]
            b0,d0,_=next(z for z in J if z[0])
            assert sum(a*w for a,u,w in J)%p==0
            assert sum(u*w for a,u,w in J)%p==F[v,k]
            if F[v,k]:
                c=d0*pow(F[v,k],-1,p)%p
                assert (d0-c*sum(u*w for a,u,w in J))%p==0
                assert (b0-c*sum(a*w for a,u,w in J))%p==b0
            else:assert all(not u for a,u,w in J)
            stats["eligible level-zero cancellations"]+=1
        def reaches(j):
            src=(start(j),0)
            init={u for u,w in succ[src]} if principal else {src}
            seen=init-gone
            todo=list(seen)
            for u in todo:
                for w,a in succ[u]:
                    if w not in gone and w not in seen:
                        seen.add(w);todo.append(w)
            return any(v==term(b) for v,t in seen)
        R={j for j in leaves[1:] if reaches(j)}
        assert i in R
        for j in leaves[1:]:
            expected=(-val(P[i]))%p if not principal and j==i else 0
            assert F[start(j),0]==expected
        if principal:
            assert all((start(j),0) in gone for j in R)
            stats["other reachable private starts"]+=len(R)-1
        else:assert R=={i}
        stats['principal' if principal else 'auxiliary']+=1

if __name__=="__main__":
    for k in range(5):test(k,False)
    for k in range(1,7):test(k,True)
    print(stats)

