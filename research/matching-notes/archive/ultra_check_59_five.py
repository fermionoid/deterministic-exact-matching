"""Reduction to a short independent enumeration on five baseline pairs.
Pick one negative witness for each triple. Seek cubic bridgeless combinations.
"""
from itertools import combinations,product,permutations
from collections import Counter
V=tuple(range(5));T=list(combinations(V,3))
def possible(t):
    a,b,c=t
    for i,j,k in product((0,1),repeat=3):
        yield ((2*a+i,2*b+j),(2*a+1-i,2*c+k),(2*b+1-j,2*c+1-k))
def bridgeless(X,pattern):
    E=[e for t in pattern for e in X[t]]
    assert len(E)==15
    adj=[[] for _ in range(10)]
    for i,(x,y) in enumerate(E):
        adj[x].append((y,i));adj[y].append((x,i))
    assert all(len(row)==3 for row in adj)
    seen={};low={}
    def visit(v,prev):
        seen[v]=low[v]=len(seen)
        for w,i in adj[v]:
            if i==prev:continue
            if w not in seen:
                if not visit(w,i) or low[w]>seen[v]:return False
                low[v]=min(low[v],low[w])
            else:low[v]=min(low[v],seen[w])
        return True
    return all(visit(v,-1) for v in range(10) if v not in seen)
def certify(X,H):
    # A singleton cut is automatic by cubic degrees. Test size 3 and 5 (complements suffice).
    edges=[e for t in H for e in X[t]]
    assert all(sum(v in e for e in edges)==3 for v in range(10))
    for p in (3,5):
        for W in combinations(range(10),p):
            if p==5 and W[0]!=0:continue
            mask=sum(1<<v for v in W)
            inside=sum(mask>>u&1 and mask>>v&1 for u,v in edges)
            assert 3*p-2*inside>=3

def scan():
    patterns=[]
    for perm in permutations(range(1,5)):
        if perm[0]>perm[-1]:continue
        a=(0,)+perm+(0,)
        patterns.append([tuple(i for i in V if i not in (u,v)) for u,v in zip(a,a[1:])])
    assert len(patterns)==12
    for z in (0,1):
        color=[0,1]*3+[0,0,z,z]
        choices=[]
        for t in T:
            L=[P for P in possible(t) if sum(color[u]!=color[v] for u,v in P)==sum(i<3 for i in t)%2]
            if t==(0,1,2):L=L[:1]
            if t in [(0,1,3),(0,1,4)]:L=L[:1]
            choices.append(L)
        counts=Counter()
        for data in product(*choices):
            X=dict(zip(T,data))
            k=next((k for k,H in enumerate(patterns) if bridgeless(X,H)),-1)
            counts[k]+=1
            assert k>=0,X
            certify(X,patterns[k])
        assert sum(counts.values())==(8192,1024)[z]
        print('side',z,'choice sizes',list(map(len,choices)),'count',sum(counts.values()),'first successes',sorted(counts.items()))
def tournament():
    E={(2*i,2*i+1) for i in V}
    for i in V:
        for k in [1,2]:
            for b in (0,1):E.add(tuple(sorted((2*i+k-1,2*((i+k)%5)+b))))
    def pm(S):
        if not S:yield frozenset();return
        a=min(S)
        for b in sorted(S-{a}):
            if (a,b) not in E:continue
            for Q in pm(S-{a,b}):
                yield Q if b==a+1 and a%2==0 else Q|{a//2,b//2}
    L=list(pm(set(range(10))))
    assert set(L)=={frozenset(x) for k in [0,3,4,5] for x in combinations(V,k)}
    print('tournament',len(E),sorted(Counter(map(len,L)).items()))
if __name__=='__main__':
    tournament()
    scan()

