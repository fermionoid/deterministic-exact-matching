"""Independent Edmonds-search stress checks with exact dyadic integer time.
Uses no matching package. The projection cutoffs here can be much smaller
than the theorem's k to test its formal contraction identities separately.
"""
from itertools import combinations
from collections import Counter
from functools import lru_cache
from random import Random
S=Counter()
rng=Random(267)

def vertices(B):
    while B:
        bit=B&-B
        yield bit.bit_length()-1
        B-=bit

def cross(B,e):
    i,j=e
    return ((B>>i)^(B>>j))&1

def check(n,E,roots):
    # Edge numbers 0,...,n/2-2 form M, holes 0 and 1.
    p=n//2-1
    Q=1<<(2*n+4)
    full=(1<<n)-1
    adj=[[] for _ in range(n)]
    mate={}
    for r,(i,j) in enumerate(E):
        adj[i].append((r,j))
        adj[j].append((r,i))
        if r<p:mate[i]=j;mate[j]=i
    assert set(mate)==set(range(2,n))
    def optimum(cost):
        @lru_cache(None)
        def dp(U):
            if not U:return (0,())
            i=next(vertices(U))
            ans=(10**8,())
            for r,j in adj[i]:
                if cost[r] is None or not (U>>j)&1:continue
                w,F=dp(U^(1<<i)^(1<<j))
                if w+cost[r]<ans[0]:ans=(w+cost[r],F+(r,))
            return ans
        return dp
    opt=optimum([int(i>=p) for i in range(len(E))])
    assert opt(full)[0]<10**8
    t=0
    stamp={i:0 for i in roots}
    out={1<<v for v in roots}
    inner=set()
    parent={u:0 for u in out}
    base={1<<i:i for i in range(n)}
    y=[0]*n
    z={}
    birth={}
    def value(e,y,z):
        i,j=e
        return y[i]+y[j]+sum(a for C,a in z.items() if cross(C,e))
    def chain(u):
        ans=[]
        while u:
            ans.append(u);u=parent[u]
        return ans
    while True:
        S["events"]+=1
        assert sum(y)+sum(z.values())==len(roots)*t
        assert len(out)-len(inner)==len(roots)
        atom={i:B for B in out|inner for i in vertices(B)}
        assert len(atom)==len(stamp)==sum(B.bit_count() for B in out|inner)
        assert sum(abs(a) for a in y)+sum(B.bit_count()*a for B,a in z.items())==sum(t-x for x in stamp.values())
        options=[]
        for j,e in enumerate(E):
            slack=(j>=p)*Q-value(e,y,z)
            assert slack>=0 and (j>=p or slack==0)
            a,b=e
            A,B=atom.get(a,0),atom.get(b,0)
            if A not in out:
                a,b=b,a;A,B=B,A
            if A not in out or B==A or B in inner:continue
            speed=1+(B in out)
            assert not slack%speed
            options.append((slack//speed,A,B,b))
        assert options
        dt=min(x[0] for x in options)
        _,A,B,b=rng.choice([x for x in options if x[0]==dt])
        for u in out:
            if u in z:z[u]+=dt
            else:y[base[u]]+=dt
        for u in inner:y[base[u]]-=dt
        t+=dt
        if not B:
            if b not in mate:break
            c=mate[b]
            assert c not in stamp and b not in stamp
            stamp[b]=stamp[c]=t
            inner.add(1<<b)
            out.add(1<<c)
            parent[1<<b]=A
            parent[1<<c]=1<<b
            continue
        P,R=chain(A),chain(B)
        if P[-1]!=R[-1]:break
        lca=next(v for v in P if v in R)
        assert lca in out
        sub=set(P[:P.index(lca)+1]+R[:R.index(lca)+1])
        C=sum(sub)
        assert C not in z and C.bit_count()%2
        for u in list(parent):
            if u not in sub and parent[u] in sub:parent[u]=C
        parent[C]=parent[lca]
        for u in sub:del parent[u]
        out-=sub
        inner-=sub
        out.add(C)
        base[C]=base[lca]
        assert stamp[base[C]]==min(stamp[i] for i in vertices(C))
        z[C]=0
        birth[C]=t
    S["searches"]+=1
    S["with flowers"]+=int(bool(z))
    S["nested"]+=int(any(A!=B and A&B==A for A in z for B in z))
    S["changing base time"]+=int(any(A!=B and A&B==A and stamp[base[B]]<stamp[base[A]] for A in z for B in z))
    assert opt(full)[0]*Q==len(roots)*t
    # Does some perfect matching use only tight edges and cross EVERY
    # stored flower once, even when the terminal dual price vanishes?
    costs=[sum(cross(B,e) for B in z) if value(e,y,z)==(i>=p)*Q else None for i,e in enumerate(E)]
    cost,F=optimum(costs)(full)
    assert cost==len(z)
    assert all(sum(cross(B,E[i]) for i in F)==1 for B in z)
    if len(roots)==1:
        for C in out:
            for v in vertices(C):
                assert opt(full^(1<<v)^2)[0]*Q<=t-y[v]
                S['single motions']+=1
    for C in z:
        subz=[A for A in z if A&C==A]
        b=base[C]
        assert all(opt(C^(1<<v))[0]<10**8 for v in vertices(C))
        assert all(sum(cross(A,e) for e in E[:p] if (C>>e[0]&1) and (C>>e[1]&1))==
                   (not (A>>b&1)) for A in subz)
        h=sum(y[v] for v in vertices(C))+sum(z[A] for A in subz)
        assert h==y[b]+sum(z[A] for A in subz if (A>>b)&1)
        assert h==birth[C]+z[C]-stamp[b]
        assert sum(abs(y[i]) for i in vertices(C))+sum(A.bit_count()*z[A] for A in subz)<=C.bit_count()*h
    start={A:birth[A]-stamp[base[A]] for A in z}
    times={0,t}|{abs(a) for a in y}|set(start.values())|{start[A]+z[A] for A in z}
    times.update((x+y)//2 for x,y in zip(sorted(times),sorted(times)[1:]))
    for s in sorted(times):
        Y=[max(-s,min(s,a)) for a in y]
        Z={A:max(0,min(s-start[A],z[A])) for A in z}
        assert sum(Y)+sum(Z.values())==len(roots)*s
        S['truncations']+=1
        for i,e in enumerate(E):
            val=value(e,Y,Z)
            assert val<=max(0,value(e,y,z))<=(i>=p)*Q
            assert i>=p or val==0
        for k in (1,3,5,7,11):
            small=[C for C in z if C.bit_count()<=k]
            big=set(z)-set(small)
            top=[C for C in small if all(C==B or C&B!=C for B in small)]
            atoms=top+[1<<v for v in vertices(full^sum(top))]
            atom={v:B for B in atoms for v in vertices(B)}
            def projected(B,Y,Z):
                return sum(Y[v] for v in vertices(B))+sum(Z[A] for A in small if A&B==A)
            H={A:projected(A,y,z) for A in atoms}
            P={A:projected(A,Y,Z) for A in atoms}
            assert all(P[A]==max(-s,min(s,H[A])) for A in atoms)
            assert all(start[B]>=abs(H[A]) for A in atoms for B in big if A&B==A)
            sums=0
            degrees=Counter()
            for r,e in enumerate(E):
                A,B=map(atom.get,e)
                if A==B:continue
                m=P[A]+P[B]+sum(Z[C] for C in big if cross(C,e))
                assert m<=k*Q
                if min(abs(H[A]),abs(H[B]))>=s>k*Q:assert m in (0,-2*s)
                if m>0:
                    if s>k*Q:assert min(abs(H[A]),abs(H[B]))<s
                if r in F:
                    degrees[A]+=1
                    degrees[B]+=1
                    sums+=m
                S['quotient edge tests']+=1
            assert all(degrees[A]==1 for A in atoms)
            assert sums==len(roots)*s
            if s>k*Q:
                m=sum(abs(a)<s for a in H.values())
                assert k*m*Q>=len(roots)*s
                S['low-price tests']+=1

def run(n,extra):
    E=[(i,i+1) for i in range(2,n,2)]+extra
    for r in ([0],[0,1]):check(n,E,r)

if __name__=='__main__':
    for n in (2,4,6,8,10,12):
        for _ in range(70):
            order=list(range(n));rng.shuffle(order)
            E=list(zip(order[::2],order[1::2]))
            E.extend((i,j) for i,j in combinations(range(n),2) if not (i,j)==(0,1) and rng.random()<.24)
            run(n,E)
    print('random',S,flush=True)
    for n in (32,46,60):
        E=[(0,2),(3,4),(5,6),(7,3),(0,8),(9,10),(11,12),(13,14),(15,3),
           (5,16)]+[(v,v+1) for v in range(17,n-1,2)]+[(n-1,1)]
        run(n,E)
    print('total',S)
