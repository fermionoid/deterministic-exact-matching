"""Independent check of support_gap.md. No imports from the project."""
from itertools import combinations, product
from collections import Counter, defaultdict
from fractions import Fraction as Q
from random import Random
from math import floor

stats = Counter()
rng = Random(116)
def covered(U,E):
    """All matchings of the whole shore U, permitting distinct outside mates."""
    inc = defaultdict(list)
    for i,(a,b) in enumerate(E):
        inc[a].append((i,b))
        inc[b].append((i,a))
    def rec(left,used):
        if not left:
            yield frozenset()
            return
        a = min(left)
        for i,b in inc[a]:
            if b not in used:
                for M in rec(left-{a,b},used|{a,b}):
                    yield M|{i}
    return rec(set(U),set())

def cut(E,U):
    return frozenset(i for i,(a,b) in enumerate(E) if (a in U)!=(b in U))

def forced_gap(E,pm):
    a=min(pm.values())
    pairs={}
    for M,w in pm.items():
        for p in combinations(sorted(M),2):
            pairs[p]=min(w,pairs.get(p,w))
    z=min((w for w in pairs.values() if w>a),default=None)
    assert z == min((w for w in pm.values() if w>a),default=None)
    F=[M for M in pm if pm[M]==a]
    assert set().union(*F)==set(range(len(E)))
    stats['graphs']+=1
    stats['PM']+=len(pm)
    stats['constant' if z is None else 'positive gap']+=1
    return a, None if z is None else z-a, F

def automatic_tree(V,E,F):
    # List every nontrivial tight cut, choose an arbitrary maximal compatible family.
    cand=[]
    for r in range(3,len(V)-2,2):
        for s in combinations(sorted(V-{0}),r):
            C=cut(E,s)
            if all(len(M&C)==1 for M in F):
                cand.append(set(s))
    rng.shuffle(cand)
    fam=[V]
    for S in cand:
        if all(S<T or T<S or not S&T for T in fam):
            fam.append(S)
    edges=[(j,min((i for i,T in enumerate(fam) if S<T),key=lambda i:len(fam[i])))
           for j,S in enumerate(fam) if j]
    bags=[S.copy() for S in fam]
    for i,j in edges:
        bags[j]-=fam[i]
    return bags,edges

def verify(n,E,price,tree=None,full=True):
    V=set(range(n))
    pm={M:sum(price[i] for i in M) for M in covered(V,E)}
    a,g,F=forced_gap(E,pm)
    bags,edges=tree or automatic_tree(V,E,F)
    assert set().union(*bags)==V and sum(map(len,bags))==n
    adj=[[] for b in bags]
    for i,j in edges:
        adj[i].append(j)
        adj[j].append(i)
    ends=[set(pair) for pair in E]
    def valid(M):
        return len(set().union(*(ends[i] for i in M)))==2*len(M)
    def side(v,p):
        return bags[v].union(*(side(w,v) for w in adj[v] if w!=p))
    shores={(v,p):side(v,p) for v in range(len(bags)) for p in adj[v]}
    for U in shores.values():
        assert 3<=len(U)<=n-3 and len(U)%2
        assert all(len(M&cut(E,U))==1 for M in F)
    for v in range(len(bags)):
        atoms=[{j} for j in bags[v]]+[shores[w,v] for w in adj[v]]
        # Maximality, including nodes without any original vertices.
        for r in range(3,len(atoms)-2,2):
            for I in combinations(atoms[1:],r):
                C=cut(E,set().union(*I))
                assert any(len(M&C)!=1 for M in F)
    maxlocal=maxvariation=0
    for root in range(len(bags)):
        par={root:None}
        order=[root]
        for v in order:
            for w in adj[v]:
                if w!=par[v]:
                    par[w]=v
                    order.append(w)
        assert len(order)==len(bags)
        ch={v:[w for w in adj[v] if w!=par[v]] for v in order}
        U={v:V if v==root else shores[v,par[v]] for v in order}
        C={v:cut(E,U[v]) for v in order}
        def level(v,M):
            return 0 if v==root else (len(C[v]&M)-1)//2
        def code(v,M):
            return level(v,M),tuple(code(w,M) for w in ch[v])
        values={}
        for M,w in pm.items():
            s={v:level(v,M) for v in order}
            k=0 if w==a else floor((w-a)/g)
            b={v:sum(s[h] for h in ch[v])-s[v] for v in order}
            loc=max(b[v]+2*s[v] for v in order)
            variation=sum(map(abs,b.values()))
            assert loc<=4*k+4 and variation<=8*k+8
            if w!=a:
                assert loc<=4*(w-a)/g and variation<=8*(w-a)/g
            maxlocal=max(maxlocal,loc)
            maxvariation=max(maxvariation,variation)
            recovered={}
            for v in reversed(order):
                recovered[v]=sum(recovered[h] for h in ch[v])-b[v]
            assert recovered==s and recovered[root]==0
            key=tuple(b[v] for v in order)
            assert values.setdefault(key,w)==w
        stats['roots']+=1
        if not full:
            continue
        # Store only successful rows, test every row (including nonextendible ones).
        tab={}
        for v in reversed(order):
            tab[v]=defaultdict(dict)
            kids=ch[v]
            boundary=[frozenset()] if v==root else [
                frozenset(t) for j in range(1,min(len(C[v]),len(U[v]),n-len(U[v]))+1,2)
                for t in combinations(C[v],j) if valid(t)]
            for codes in product(*(tab[h] for h in kids)):
                maps={h:tab[h][sig] for h,sig in zip(kids,codes)}
                high=[h for h,sig in zip(kids,codes) if sig[0]>0]
                low=[h for h in kids if h not in high]
                for parts in product(boundary,*(maps[h] for h in high)):
                    D=parts[0]
                    J=frozenset().union(*parts)
                    if not valid(J) or any(C[h]&J!=B for h,B in zip([v]+high,parts)):
                        continue
                    if any(len(C[h]&J)>1 or (C[h]&J and C[h]&J not in maps[h]) for h in low):
                        continue
                    slots=[{next(iter(B)) for B in maps[h]} for h in low if not (C[h]&J)]
                    slots.extend(cut(E,{u}) for u in bags[v] if not (cut(E,{u})&J))
                    def solve(left):
                        if not left:
                            return frozenset()
                        for j in range(1,len(left)):
                            options=left[0]&left[j]
                            if options:
                                more=solve(left[1:j]+left[j+1:])
                                if more is not None:
                                    return more|{min(options)}
                        return None
                    add=solve(slots)
                    if add is not None:
                        R=J|add
                        H=R.union(*(maps[h][R&C[h]] for h in kids))
                        sig=(level(v,D),codes)
                        assert valid(H) and code(v,H)==sig and H&C[v]==D
                        tab[v][sig][D]=H
            truth=defaultdict(set)
            for H in covered(U[v],E):
                sig=code(v,H)
                D=H&C[v]
                truth[sig].add(D)
                if sig in tab[v] and tab[v][sig].get(D)==H:
                    stats['confirmed witnesses']+=1
            assert {s:set(d) for s,d in tab[v].items()}==truth
            stats['rows']+=sum(map(len,truth.values()))
            stats['tables']+=1
        assert set(pm.values())=={pm[d[frozenset()]] for d in tab[root].values()}
    return g,maxlocal,maxvariation

def petersen(q):
    E=[(i,(i+1)%5) for i in range(5)]+[(5+i,5+(i+2)%5) for i in range(5)]
    E.extend((i,i+5) for i in range(1,5))
    p=[0]+list(range(10,10+2*q))+[5]
    E.extend(zip(p,p[1:]))
    bags=[set(range(5))]+[{10+2*i,11+2*i} for i in range(q)]+[set(range(5,10))]
    price=[int(i in cut(E,bags[0])) for i in range(len(E))]
    ans=verify(10+2*q,E,price,(bags,[(i,i+1) for i in range(q+1)]),q<10)
    assert ans==(4,4,8)
    print('Petersen q, g, maxima',q,*ans)

def star(q):
    E=[(3*i+j,3*i+(j+1)%3) for i in range(q) for j in range(3)]
    def port(i,j):
        return 3*i+((j-i)%q-1)%3
    E.extend((port(i,j),port(j,i)) for i,j in combinations(range(q),2))
    E+=[E[-1],E[0]]
    bags=[set()]+[set(range(3*i,3*i+3)) for i in range(q)]
    big=2**169+51
    price=[Q(sum(j*(i in cut(E,S)) for j,S in enumerate(bags)),big)
           +big*(u+v-3*q) for i,(u,v) in enumerate(E)]
    print('star',q,verify(3*q,E,price,(bags,[(0,j+1) for j in range(q)])))

def random_cases():
    for n in (6,8,10):
        V=set(range(n))
        pairs=list(combinations(range(n),2))
        allpm=list(covered(V,pairs))
        for _ in range(50):
            family=[set(rng.sample(range(n),rng.choice(range(3,n-2,2))))
                    for j in range(rng.randrange(1,5))]
            tolls=[Q(rng.randrange(1,8),rng.randrange(1,12)) for S in family]
            cost=[sum(t*((u in S)!=(v in S)) for t,S in zip(tolls,family)) for u,v in pairs]
            allowed=[M for M in allpm if all(len(cut(pairs,S)&M)==1 for S in family)]
            if not allowed:
                continue
            chosen=rng.sample(allowed,min(len(allowed),rng.randint(4,10)))
            keep=sorted(set().union(*chosen))
            seen={0}
            for j in range(n):
                seen.update(u for i in keep if set(pairs[i])&seen for u in pairs[i])
            if seen!=V:
                continue
            keep.append(rng.choice(keep))
            verify(n,[pairs[i] for i in keep],[cost[i] for i in keep])

if __name__=='__main__':
    for q in (1,5,40):
        petersen(q)
    star(4)
    star(6)
    E=[(0,1),(0,2),(1,2),(0,3),(0,4),(3,4),(5,6),(6,7),(7,5),(0,5),(1,6),(2,7),(3,6),(4,7)]
    for S in ({0,1,2},{0,3,4}):
        verify(8,E,[int(i>=9) for i in range(len(E))],
               ([set(range(5))-S,S,{5,6,7}],[(0,1),(0,2)]))
    random_cases()
    assert stats['rows']==stats['confirmed witnesses']
    print(dict(stats))


def forest_budget():
    # Use two components. First is a subdivided Petersen, second a triangular prism.
    # Paths on the first component have both edges directed away from the center.
    E=[(i,(i+1)%5) for i in range(5)]+[(5+i,5+(i+2)%5) for i in range(5)]
    E+=[(i,i+5) for i in range(1,5)]+[(0,10),(10,11),(11,5)]
    E+=[(12+j+i,12+j+(i+1)%3) for j in (0,3) for i in range(3)]
    E+=[(12+i,15+i) for i in range(3)]
    cuts=[cut(E,set(range(5))),cut(E,set(range(5,10))),cut(E,{12,13,14})]
    by_s={}
    a=Q(-100,7)+1+Q(7,5)
    for M in covered(set(range(18)),E):
        w=Q(-100,7)+len(M&cuts[0])+Q(7,5)*len(M&cuts[2])
        s=tuple((len(M&C)-1)//2 for C in cuts)
        assert by_s.setdefault(s,w)==w
    assert len(by_s)==4 and min(by_s.values())==a
    g=min(w-a for w in by_s.values() if w>a)
    assert g==Q(14,5)
    def balanced(m,t):
        if m==2:
            for j in range(-(t//2),t//2+1):
                yield (j,-j)
            return
        assert m==3
        for j in range(-t,t+1):
            for z in range(-(t-abs(j)),t-abs(j)+1):
                if abs(j+z)+abs(j)+abs(z)<=t:
                    yield (j,z,-j-z)
    checks=0
    for delta in [Q(1,7),g-Q(1,17),g,g+Q(1,4),4,2*g,4+g]:
        r=a+delta
        k=floor(delta/g)
        L=8*k+8
        reached=set()
        admitted=set()
        for b in balanced(3,L):
            for d in balanced(2,L-sum(map(abs,b))):
                checks+=1
                s=(-b[1],-b[2],-d[1])
                assert b[0]==sum(s[:2]) and d[0]==s[2]
                if min(s)<0 or s[0]+s[1]>4*k+4 or s[2]>4*k+4:
                    continue
                if any(2*h+1>len(C) for h,C in zip(s,cuts)):
                    continue
                if s in by_s:
                    admitted.add(by_s[s])
                    if by_s[s]<=r:
                        reached.add(by_s[s])
        assert reached=={w for w in by_s.values() if w<=r}
        if delta==Q(1,7):
            assert admitted>reached
    print('forest, balanced candidates checked',checks)

if __name__=='__main__':
    forest_budget()
