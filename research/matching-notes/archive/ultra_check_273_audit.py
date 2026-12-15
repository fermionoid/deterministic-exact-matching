"""Independent physical matching enumeration and probes for round 273."""
from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random
from hamming_chain import Chain, dual, choose


def enumerate_pm(n, E):
    # Keep all physical parallel copies. Use no graph helpers.
    inc = [[] for _ in range(n)]
    for i, (a,b,_) in enumerate(E):
        if a != b:
            inc[a].append((i,b))
            inc[b].append((i,a))
    out = set()
    stack = [(set(range(n)), frozenset())]
    while stack:
        U, part = stack.pop()
        if not U:
            out.add(part)
            continue
        x = min(U, key=lambda x:len(inc[x]))
        for e,z in inc[x]:
            if z in U:
                stack.append((U-{x,z}, part | {e}))
    return out


def check_pm(n, E, A):
    assert sorted(x for i in A for x in E[i][:2]) == list(range(n))
    return sum(E[i][2] for i in A)


def one_cycle(E, S):
    adj = {}
    for i in S:
        x,y,_ = E[i]
        adj.setdefault(x,set()).add(y)
        adj.setdefault(y,set()).add(x)
    reached = set()
    stack = [next(iter(adj))]
    while stack:
        x = stack.pop()
        if x not in reached:
            reached.add(x)
            stack.extend(adj[x])
    return reached == set(adj)


def check_answer(n, E, r, s, eps, answer, legal, weights):
    tag = answer[0]
    if tag == 'NO':
        assert r not in weights and len(answer) == 1
    elif tag == 'YES':
        assert answer[1] in legal
        assert check_pm(n,E,answer[1]) == r
    elif tag == 'MOD':
        _, X, q, Z = answer
        assert X in legal and 2 <= q <= s+1
        w = check_pm(n,E,X)
        assert max(len(Z),abs(w-r)) <= n*eps
        assert set(Z) <= set(range(n))
        assert all((a in Z) == (b in Z) for a,b,_ in (E[e] for e in X))
        for Y in legal:
            if len(X-Y) <= s and all(v not in Z for e in X-Y for v in E[e][:2]):
                assert (check_pm(n,E,Y)-w) % q == 0
    else:
        assert answer == ('UNKNOWN',)


def small():
    rng = Random(273)
    totals = Counter()
    stats = Counter()
    for case in range(400):
        n = (case % 15) if case < 60 else 2*rng.randint(2,7)
        E = [(i,i+1,rng.randrange(2)) for i in range(0,n-1,2) if case%4]
        if n:
            E += [(rng.randrange(n),rng.randrange(n),rng.randrange(2))
                  for _ in range(rng.randrange(n,2*n+1))]
        if case%3 and E:
            a,b,w = rng.choice(E)
            E += [(b,a,1-w),(b,a,w)]
        rng.shuffle(E)
        G = Chain(n,E)
        legal = enumerate_pm(n,E)
        weights = {check_pm(n,E,A) for A in legal}
        reps = {}
        for i,(a,b,w) in enumerate(E):
            if a != b:
                reps.setdefault((min(a,b),max(a,b),w),i)
        ids = set(reps.values())
        reduced = [M for M in legal if M <= ids]
        assert ids == set(G.E)
        s = rng.randint(1,6)
        eps = rng.choice([Fraction(1,4),Fraction(1,7),Fraction(1,10001)])
        for X in sorted(reduced,key=lambda x:sorted(x))[:3]:
            reference = {X^Y for Y in reduced
                         if X!=Y and len(X-Y) <= s and one_cycle(E,X^Y)}
            found = list(G.circles(X,s))
            assert {d for _,_,d in found} == reference and len(found)==len(reference)
            for h,old,d in found:
                assert old == d&X
                assert h == check_pm(n,E,X^d)-check_pm(n,E,X)
            totals["circle_lists"] += 1
            Y = rng.choice(reduced)
            D = rng.choice((1,2,4,8,12,20))
            seq, cut = G.path(X,Y,[frozenset(range(n))],D)
            if cut:
                U,S,cap = cut
                assert 0 < len(S) < n
                assert all(sum((a in S) != (b in S) for a,b,_ in (E[i] for i in M))
                           <= cap for M in legal)
                totals["local_cut"] += 1
            else:
                assert seq[0] == X and seq[-1] == Y
                assert all(M in legal for M in seq)
                assert all(len(U-V) <= D for U,V in zip(seq,seq[1:]))
                totals["local_path"] += 1
        for r in range(-1,n//2+2):
            for probe in (None,(1,1,2),(8,1,1),(16,1,3),(5,2,2)):
                answer = G.decide(r,s,eps,probe=probe)
                if probe is None:
                    assert answer[0] in ('YES','NO')
                try:
                    check_answer(n,E,r,s,eps,answer,legal,weights)
                except AssertionError:
                    print('bad',n,E,r,s,eps,probe,answer)
                    raise
                totals[('small_' if probe is None else 'probe_') + answer[0]] += 1
        stats.update(G.stats)
    print("independent physical checks",totals,stats)


def fractional():
    E = [(i,(i+1)%10,i%2) for i in range(10)]
    E += [(j,j+1,c) for j in (10,12,14) for c in (0,1)]
    legal = enumerate_pm(16,E)
    for m in [1,2,Fraction(3,2),3]:
        try:
            ans = Chain(16,E).decide(3,1,Fraction(1,4),probe=(16,1,m))
        except ValueError as e:
            assert m == Fraction(3,2)
            print("probe m",m,"rejected",e)
            continue
        print("probe m",m,ans)
        if m == Fraction(3,2):
            _,X,q,Z = ans
            Y = X ^ {14,15}
            assert X in legal and Y in legal and len(X-Y)==1 and Z.isdisjoint({14,15})
            assert (check_pm(16,E,Y)-check_pm(16,E,X)) % q != 0


def long_cut():
    n = 4004
    E = [(i,(i+1)%n,0) for i in range(n)]
    M = set(range(1,2001,2)) | set(range(2002,n,2))
    assert len(M) == n//2-1
    C = [(u,v,int(i not in M)) for i,(u,v,_) in enumerate(E)]
    y,z,W = dual(n,C,M)
    assert check_pm(n,C,W) == 1001
    S,cap,kind = choose(n,y,z,1001)
    assert n-5 >= len(S) >= 5 and cap <= n//10
    real = max(sum((i in S) != ((i+1)%n in S) for i in range(a,n,2))
               for a in (0,1))
    assert real <= cap
    print("large-L cut",n,len(S),cap,real,kind)



def bridge(negative, positive, copies=40):
    """Force an actual conflict cascade in Chain.collect, then use interpolate."""
    E = []
    base = set()
    n = 0

    def pair(col):
        nonlocal n
        e = len(E)
        base.add(e)
        E.append((n,n+1,col))
        n += 2
        return e

    def ring(edges, col):
        new = set()
        for a,b in zip(edges,edges[1:]+edges[:1]):
            new.add(len(E))
            E.append((E[a][1],E[b][0],col))
        return set(edges) | new

    s = 2 + max(negative+positive)
    C0 = 2*s*s+2*s
    switch = set()
    for neg,pos in zip(negative,positive):
        pivot = pair(1)
        switch |= ring([pivot]+[pair(1) for _ in range(s)],1)
        links = [pair(0) for _ in range(2*copies)]
        for i in range(copies):
            share = links[max(0,2*i-1):2*i+1]
            private = ([pivot] if i==0 else []) + [pair(1) for _ in range(neg-int(i==0))]
            ring(share+private,0)
            ring(links[2*i:2*i+2]+[pair(0) for _ in range(pos-2)],1)
    switch |= ring([pair(0) for _ in range(C0+1)],1)
    final = ring([pair(0) for _ in range(C0+2)],1)
    U = frozenset(base)
    V = U ^ switch
    W = V ^ final
    r = check_pm(n,E,V)+1
    assert check_pm(n,E,U) <= r-C0 and check_pm(n,E,W) >= r+C0
    G = Chain(n,E)
    tabs = []
    for X,Y,expect in [(U,V,{-j for j in negative}),(V,W,set(positive))]:
        tab,q,_,_ = G.collect(X,s,copies)
        assert q == 1 and set(tab) == expect
        same = {h:[(old,d) for old,d in row if old <= Y] for h,row in tab.items()}
        assert all(len(row)>=copies-1 for row in same.values())
        assert G.fill(X,same,r) is None and G.fill(Y,same,r) is None
        tabs.append(same)
    left,right = ({e for l in t.values() for old,d in l for e in old} for t in tabs)
    assert len(left & right) == (copies-1)*2*len(negative)
    ans = G.interpolate([U,V,W],r,s,copies,Fraction(1,4))
    assert G.stats['bridge']==1 and G.stats['single']==0
    assert ans[0]=='YES' and check_pm(n,E,ans[1]) == r
    print("bridge",negative,positive,n,r,len(left & right),len(ans[1]-V),G.stats)


def integral(simple):
    L,K = (8,16) if simple else (6,8)
    n = 2*(L+K)
    E = [(2*i,2*i+1,0) for i in range(L+K)]
    for start,l in [(0,L),(L,K)]:
        E += [(2*(start+i),2*(start+(i+1)%l)+1,1) for i in range(l)]
    if simple:
        E += [(2*i,2*(i+2)+1,0) for i in (0,2)]
        E += [(2*(i+1),2*i+1,0) for i in (L-4,L-2,L+K-8,L+K-6)]
    else:
        E += [(2*i,2*i+1,1) for i in (0,2,L,L+1)]
        E += [(2*i,2*(i+2)+1,0) for i in (0,2)]
    E += [(2*(i+1),2*i+1,1) for i in (L+K-4,L+K-2)]
    if simple:
        assert len(set((a,b) for a,b,c in E))==len(E)
    G = Chain(n,E)
    r = L-1
    ans = G.decide(r,2,Fraction(1,4))
    assert ans[0]=='YES' and check_pm(n,E,ans[1]) == r
    print("ordinary",n,r,sorted(ans[1]))
    U = G.opt(G.V,lambda e:-E[e][2])
    W = G.opt(G.V,lambda e:E[e][2])
    D = 4*max(L,K)
    seq,_ = G.path(U,W,[frozenset(range(n))],D)
    assert [G.w(X) for X in seq] == [0,L,L+K]
    for X,Y in zip(seq,seq[1:]):
        tab,q,_,_ = G.collect(X,2,2)
        print("gcd",q,"before/after",
              {k:(len(v),sum(old<=Y for old,_ in v)) for k,v in tab.items()})
    try:
        output = G.decide(r,2,Fraction(1,4),probe=(D,2,2))
    except RuntimeError as e:
        assert isinstance(e.__cause__,StopIteration)
        print("probe",n,(D,2,2),repr(e),G.stats)
    else:
        print("probe returned",output)
        assert output == ("UNKNOWN",) or (output[0]=="YES" and check_pm(n,E,output[1])==r)


if __name__ == "__main__":
    fractional()
    small()
    long_cut()
    for p,q in product([(2,3),(3,4)],repeat=2):
        bridge(p,q)
    integral(False)
    integral(True)

