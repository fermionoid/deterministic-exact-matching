"""Small independent enumeration of PM, cut upper bounds and witnesses."""
from collections import Counter
from random import Random
from itertools import combinations,product
from additive_general import approximate,unresolved_intervals
from additive_bip import approximate as bip
from augment_dual import dual
from general_cut import candidates,choose,spine_cuts


def truth(n,E):
    adj=[[] for _ in range(n)]
    for e,(u,v,_) in enumerate(E):
        if u!=v:
            adj[u].append((e,v))
            adj[v].append((e,u))
    def visit(V):
        if not V:
            yield frozenset()
            return
        x=min(V)
        for e,y in adj[x]:
            if y in V:
                for M in visit(V-{x,y}):
                    yield M|{e}
    return list(visit(set(range(n))))


def check(n,E,stats,method=approximate):
    F=E if method==approximate else [(i,j+n,w) for i,j,w in E]
    N=n if method==approximate else 2*n
    pool=truth(N,F)
    costs={M:sum(F[e][2] for e in M) for M in pool}
    values=set(costs.values())
    for g in {1,2,max(1,N//4)}:
        s={}
        R=method(n,E,g,s)
        assert set(R)<=values and bool(R)==bool(values)
        for t,W in R.items():
            assert 2*len(W)==N and costs[frozenset(W)]==t
        for x in values-set(R):
            assert min(R)<x<max(R)
            assert min(v for v in R if v>x)-max(v for v in R if v<x)<=g
        if g==1:
            assert set(R)==values
        stats["witnesses"]+=len(R)
        stats["splits"]+=s["splits"]
        stats["depth"]=max(stats["depth"],s["depth"])
    stats["general" if method==approximate else "bipartite"]+=1


def cut_test(n,E,M,stats,extra=False):
    pool=truth(n,E)
    if not pool:
        return
    L=min(len(P-M) for P in pool)
    y,z,W=dual(n,[(u,v,int(i not in M)) for i,(u,v,_) in enumerate(E)],M)
    assert len(set(W)-M)==L
    stats["searches"]+=1
    stats["positive blossoms"]+=sum(p>0 for p in z.values())
    stats["nested"]+=any(B<C and z[B] and z[C] for B in z for C in z)
    def test(S,cap,kind):
        crossed={i for i,(u,v,_) in enumerate(E) if (u in S)!=(v in S)}
        assert max(len(P&crossed) for P in pool)<=cap,(S,cap,E,M,y,z)
        stats["cuts "+kind]+=1
    for args in candidates(n,y,z,L):
        test(*args)
    if extra:
        Z={C:p for C,p in z.items() if p>0}
        for B in Z:
            spine={C for C in Z if B<=C}
            for args in spine_cuts(n,y,Z,spine):
                test(*args)
    S,d,kind=choose(n,y,z,L)
    if L>=200:
        h=L//100
        assert 2*min(len(S),n-len(S))>=h and d*h<=n
    return L,len(S),d,kind


def main():
    r=Random(81081)
    c=Counter()
    for a in product((None,0,1),repeat=6):
        E=[(i,j,w) for (i,j),w in zip(combinations(range(4),2),a) if w!=None]
        check(4,E,c)
    for n in (0,2,4,6,8,10,12):
        for trial in range(90):
            E=[(i,j,r.randrange(2)) for i,j in combinations(range(n),2)
               if r.random()<.28]
            if trial%3:
                E.extend((i,i+1,r.randrange(2)) for i in range(0,n,2))
            if E:
                E+=[(E[0][0],E[0][1],1-E[0][2]),(0,0,1)]
            check(n,E,c)
    for n in range(1,8):
        for _ in range(100):
            E=[(i,j,r.randrange(2)) for i in range(n) for j in range(n)
               if i==j or r.random()<.25]
            check(n,E,c,bip)
    for n in (4,6,8,10,12):
        for trial in range(450):
            E=[(i,i+1,0) for i in range(1,n-1,2)]
            M=set(range(len(E)))
            E.extend((i,j,1) for i,j in combinations(range(n),2)
                     if r.random()<.27 and (i,j,0) not in E)
            if trial%2:
                E.extend((i,i+1,1) for i in range(0,n,2))
            cut_test(n,E,M,c,True)
    for n in (400,800):
        E=[(i,i+1,1-i%2) for i in range(n-1)]
        for step in (0,2):
            if step:
                E.extend((i,i+2,1) for i in range(0,n-2,step))
            M=set(range(1,n-1,2))
            print("large",n,step,cut_test(n,E,M,c))
    for _ in range(80):
        n=10
        E=[(i,i+1,r.randrange(2)) for i in range(0,n,2)]
        E.extend((i,j,r.randrange(2)) for i,j in combinations(range(n),2)
                 if r.random()<.23)
        # Independent 8-red jump, plus a small nonbipartite spectrum.
        E.extend((n+i,n+(i+1)%16,i%2) for i in range(16))
        n+=16
        true={sum(E[e][2] for e in P) for P in truth(n,E)}
        R=approximate(n,E,2,ranks=2)
        U=unresolved_intervals(R,2,2)
        blocks=[]
        for w in sorted(true):
            if not blocks or w-blocks[-1][-1]>2:
                blocks.append([])
            blocks[-1].append(w)
        assert set(R)<=true
        for B in blocks:
            assert set(B[:2]+B[-2:])<=set(R)
        for w in true-set(R):
            assert any(l<=w<=u for l,u in U)
        c["rank clusters"]+=len(blocks)
    print(dict(c))


if __name__=="__main__":
    main()
