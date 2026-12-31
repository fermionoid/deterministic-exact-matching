"""Independent cubic matching and exact partition tests with unlimited groups."""
from itertools import combinations,permutations
from functools import lru_cache
from collections import Counter

def gp(n=9,d=2):
    return [(i,(i+1)%n) for i in range(n)]+[(i,i+n) for i in range(n)]+[(n+i,n+(i+d)%n) for i in range(n)]

def pm(E):
    V=frozenset(x for e in E for x in e)
    def go(A):
        if not A:
            yield frozenset()
            return
        u=min(A)
        for j,(a,b) in enumerate(E):
            if u in (a,b) and a in A and b in A:
                for M in go(A-{a,b}):yield M|{j}
    return list(go(V))

def witness(E,M):
    adj={}
    for j,(a,b) in enumerate(E):
        if j in M:continue
        adj.setdefault(a,[]).append((j,b));adj.setdefault(b,[]).append((j,a))
    H=[];edges=[];cur=0
    while not H or cur!=0:
        H.append(cur)
        j,cur=next((j,b) for j,b in adj[cur] if j not in edges)
        edges.append(j)
    if len(H)<len(adj):return
    return H,edges

def solve(chords):
    n=len(chords)
    allm=(1<<n)-1
    def valid(M):
        T=sorted(x for j,P in enumerate(chords) if M>>j&1 for x in P)
        return all((i-j)%2 for i,j in zip(T,T[1:]))
    V=[m for m in range(1,allm) if valid(m)]
    @lru_cache(None)
    def covers(D):
        if not D:return Counter({0:1})
        ans=Counter()
        for G in V:
            if G&D==G and G&D&-D:
                for k,c in covers(D^G).items():ans[k+1]+=c
        return ans
    def cert(D):
        if D:
            g=next(G for G in V if G&D==G and G&D&-D and covers(D^G))
            yield [j for j in range(n) if g>>j&1]
            yield from cert(D^g)
    return V,covers(allm),list(cert(allm)) if covers(allm) else None

def cut(chords):
    N=len(chords)*2
    return [(i,k) for k in range(3,N-2,2) for i in range(N)
            if sum(((x-i)%N<k)!=((y-i)%N<k) for x,y in chords)==1]

def audit(E):
    P=pm(E);F=frozenset(range(len(E)))
    order={A:k for k,A in enumerate(P)}
    color=[(A,B,F-A-B) for A,B in combinations(P,2) if not A&B and order[B]<order[F-A-B]]
    print('PM count',len(P),'colorings',len(color))
    assert len(color)==1
    C=color[0]
    for M in C:
        H,R=witness(E,M)
        chord=[tuple(sorted(H.index(x) for x in E[i])) for i in sorted(M)]
        V,counts,part=solve(chord)
        actual={sum((j in N)<<i for i,j in enumerate(sorted(M))) for N in P if M!=N and N&M}
        assert actual==set(V)
        print('circle',H,'chords',chord,'cuts',len(cut(chord)),'groups',len(V),dict(counts),part)
        print('family',[[j for j in range(len(M)) if m>>j&1] for m in V])

if __name__=='__main__':audit(gp())
