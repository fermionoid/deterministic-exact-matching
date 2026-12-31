"""Independent finite checks for hidden_cube_cover. Uses only Python stdlib."""
from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random

stats = Counter()


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b


def matchings(n, E):
    incident = [[] for _ in range(n)]
    ends = [(1<<u) | (1<<v) for u,v,_ in E]
    for i,(u,v,_) in enumerate(E):
        incident[u].append(i)
        incident[v].append(i)

    def run(left, taken):
        if not left:
            yield taken
            return
        u = (left & -left).bit_length()-1
        for e in incident[u]:
            if ends[e] & left == ends[e]:
                yield from run(left ^ ends[e], taken | (1 << e))
    return list(run((1<<n)-1, 0))


def components(mask,E):
    adj = defaultdict(list)
    for i in bits(mask):
        u,v,_ = E[i]
        adj[u].append(i)
        adj[v].append(i)
    assert all(len(es) == 2 for es in adj.values())
    while mask:
        pending = [next(bits(mask))]
        part = 0
        while pending:
            i = pending.pop()
            if mask >> i & 1:
                mask ^= 1 << i
                part |= 1 << i
                for v in E[i][:2]:
                    pending.extend(adj[v])
        yield part


def cost(mask,E):
    return sum(E[i][2] for i in bits(mask))


def corners(m, generators):
    S={m}
    for z in generators:
        S |= {t^z for t in S}
    return frozenset(S)


def getcubes(F,E):
    # List all antipodal pairs. Components must each preserve *integer* cost.
    Cs={frozenset([m]):frozenset() for m in F}
    for m,n in combinations(F,2):
        G=frozenset(components(m^n,E))
        if any(cost(m&c,E)!=cost(n&c,E) for c in G):
            continue
        C=corners(m,G)
        assert C<=F and len(C)==2**len(G)
        assert Cs.setdefault(C,G)==G
    return Cs


def orbit(start,G,F):
    # Traverse all admissible toggles without assuming commutation.
    todo=[start]
    seen={start}
    while todo:
        m=todo.pop()
        for z in G:
            n=m^z
            if n in F and n not in seen:
                todo.append(n)
                seen.add(n)
    return frozenset(seen)


def cover(F,E):
    Cs=getcubes(F,E)
    stats['cubes']+=len(Cs)
    h=len(F)
    s={m:max(len(G) for C,G in Cs.items() if m in C) for m in F}
    for C,D in combinations(Cs,2):
        I=C&D
        if I:
            stats['intersecting pairs']+=1
            assert I==corners(min(I),Cs[C]&Cs[D])
    partitions={}
    for G in set(Cs.values()):
        S=set(F)
        parts=[]
        while S:
            orb=orbit(min(S),G,F)
            assert orb<=S and orb in Cs and Cs[orb]<=G
            parts.append(orb)
            S-=orb
        partitions[G]=parts
    for K in sorted({1,2,3,h,max(1,h//2)}):
        U={m for m in F if (1<<s[m])*K>=h}
        for direction in (False,True):
            reps=[]
            for C in sorted(Cs,key=lambda c:(len(c),sorted(c)),reverse=direction):
                if len(C)*K>=h and all(2*K*K*len(C&D)<h for D in reps):
                    reps.append(C)
            assert len(reps)<=2*K
            V=set()
            for D in reps:
                keep=[A for A in partitions[Cs[D]] if 2*K*K*len(A)>=h]
                assert len(keep)<=2*K*K
                V.update(*keep)
            assert U<=V<=F
            stats['covers']+=1
    return s


def tests(F,m):
    # For each distinct incidence vector of a monomial find its earliest degree.
    supports={tuple(range(len(F))):0}
    for i in range(m):
        for S,d in list(supports.items()):
            T=tuple(a for a in S if F[a]>>i & 1)
            if T:
                supports[T]=min(supports.get(T,m+1),d+1)
    return sorted((d,S) for S,d in supports.items())


def weights(F,E,s,p):
    R=1+sum(abs(w) for u,v,w in E)
    F=sorted(F)
    m=len(E)
    mon=tests(F,m)
    def order(c):
        return next(d for d,S in mon if sum(c[i] for i in S)%p)
    for c in product(range(p),repeat=len(F)):
        if not any(c):
            continue
        stats['coefficient tables F'+str(p)]+=1
        if min(c)==0:
            stats['partially zero']+=1
        h=len(F)
        j=order(c)
        assert sum(bool(x) for x in c)>=1<<j
        mx=max(s[X] for X,v in zip(F,c) if v)
        assert 2**(5*j) <= 2**mx*(8*R*h)**4
        # Branch with least frequency in whole table among active edges.
        active=set(range(h))
        steps=0
        prev=j
        while True:
            used=defaultdict(list)
            for i,(u,v,w) in enumerate(E):
                A={a for a in active if F[a]>>i&1}
                if any(c[a] for a in A):
                    used[u].append(A)
                    used[v].append(A)
            cand=next((L for L in used.values() if len(L)>=3),None)
            if cand is None: break
            A=min(cand,key=len)
            assert 3*len(A)<=len(active)
            active=A
            steps+=1
            nxt=order([v if i in A else 0 for i,v in enumerate(c)])
            assert nxt>=prev-1
            prev=nxt
        stats['pin steps']+=steps
        kept=0
        for i in active:
            if c[i]: kept|=F[i]
        T={F[i] for i in active if not F[i]&~kept}
        assert len(T)*3**steps<=h
        stats['full residual has zeros']+=int(len(T)>sum(bool(c[i]) for i in active))
        root=next(F[i] for i in active if c[i])
        zero=set()
        for X in T:
            for z in components(root^X,E):
                if cost(z&root,E)==cost(z&X,E): zero.add(z)
        Z=0
        for z in zero: Z|=z
        phase={i for i in active if F[i] in T and not (root^F[i])&Z}
        assert len(T)==len(phase)*2**len(zero)
        jp=order([v if i in phase else 0 for i,v in enumerate(c)])
        assert jp>=j-steps-len(zero)
        assert 5**jp*2**jp <= 4**jp*8*R*len(phase)


def graph(n,E,coeff=False):
    levels=defaultdict(set)
    for M in matchings(n,E): levels[cost(M,E)].add(M)
    stats['graphs']+=1
    for F in levels.values():
        stats['layers']+=1
        s=cover(F,E)
        if coeff:
            for p,cap in [(2,12),(3,7)]:
                if len(F)<=cap: weights(F,E,s,p)


def tie():
    E=[]
    for r in range(3):
        order = [0,1,3,2] if r==1 else [0,1,2,3]
        for i in range(4):
            E.append((4*r+order[i],4*r+order[(i+1)%4],int((r==1 and i==0)or(r==2 and i==1))))
    F={X for X in matchings(12,E) if cost(X,E)==1}
    Cs=getcubes(F,E)
    assert len(F)==4 and max(map(len,Cs))==2
    def val(M,p):return sum(pow(2,e,p) for e in bits(M))
    assert all(len({val(M,2) for M in C})==len(C) for C in Cs)
    pairs=sorted((val(M,2),val(M,3)) for M in F)
    assert pairs[0][0]==pairs[1][0] and pairs[0]!=pairs[1]
    def signed(M):
        pairs=[tuple(sorted(E[e][:2])) for e in bits(M)]
        return (-1)**sum((i<k<j<l or k<i<l<j) for (i,j),(k,l) in combinations(pairs,2))
    coeff=Counter()
    for M in F: coeff[val(M,2)]+=signed(M)
    assert all(v==0 for v in coeff.values())
    print('one-stage signed sums',dict(coeff),'two stages',pairs)


if __name__=='__main__':
    tie()
    graph(0,[],True)
    graph(5,[(i,j,0)for i,j in combinations(range(5),2)],True)
    graph(6,[(i,j,0)for i in range(3)for j in range(3,6)],True)
    graph(8,[(i,j,0)for i,j in combinations(range(8),2)])
    graph(6,[(i,i+1,0) for i in (0,2,4) for _ in range(2)],True)
    graph(4,[(i,j,0)for i,j in combinations(range(4),2)for _ in range(2)],True)
    rng=Random(170)
    for t in range(85):
        n=rng.choice([4,6,8,10])
        E=[(i,j,rng.randrange(-2,3))for i,j in combinations(range(n),2)if j==i+1 or rng.random()<.29]
        for _ in range(2):
            a,b,w=rng.choice(E)
            E.append((a,b,rng.choice([w,0,1])))
        graph(n,E,True)
    print(dict(stats))

