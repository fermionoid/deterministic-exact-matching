"""Finite check of size 5x5 with nine arcs besides the distinguished diagonal."""
from itertools import permutations, combinations, combinations_with_replacement
from collections import Counter
from ultra_check_24_project import projection
from ultra_check_24_small import cliques

n=5
P=list(permutations(range(n)))
L=[(i,j) for i in range(n) for j in range(n) if i!=j]
idx={e:i for i,e in enumerate(L)}
def code(a):return sum(1<<i for i in a)
def graph_reps():
    coord=[[idx[p[i],p[j]] for i,j in L] for p in P]
    seen=set()
    for chosen in combinations(range(len(L)),9):
        if code(chosen) in seen:continue
        links=[L[x] for x in chosen]
        for trans in coord:
            seen.add(code(trans[x] for x in chosen))
        mat=[1<<i for i in range(n)]
        for i,j in links:mat[i]|=1<<j
        for k in range(n):
            for j in range(n):
                if mat[j]>>k&1:mat[j]|=mat[k]
        if min(mat)==31:yield links
    assert len(seen)==167960

def check(arcs,stats):
    stats['graphs']+=1
    # Normalize along a spanning tree; endpoints of a diagonal receive the same further switch.
    colors=list(range(n))
    rem=[]
    for i,j in arcs:
        if colors[i]==colors[j]:
            rem.append((i,j))
        else:
            colors=[colors[i] if x==colors[j] else x for x in colors]
    assert len(rem)==5
    PS=[p for p in P if all(i==j or (i,j) in arcs for i,j in enumerate(p))]
    mat=[sum(1<<(2*(5*i+j)) for i,j in enumerate(p)) for p in PS]
    alt=[sum(1<<k for k,(i,j) in enumerate(rem) if p[i]==j) for p in PS]
    m=len(PS)
    sums={mat[i]+mat[j]+mat[0]:[] for i,j in combinations_with_replacement(range(m),2)}
    for a,b in combinations_with_replacement(range(m),2):
        for z in range(m):
            key=mat[a]+mat[b]+mat[z]
            if key in sums:sums[key].append((a,b))
    for p in range(1,32):
        stats['labels']+=1
        odd=[bin(p&x).count('1')%2 for x in alt]
        even=[i for i in range(m) if not odd[i]]
        adj=[0]*m
        banned=0
        for a,b in combinations_with_replacement(even,2):
            if any(odd[i] and odd[j] for i,j in sums[mat[a]+mat[b]+mat[0]]):
                if a==b:banned|=1<<a
            elif a!=b:
                adj[a]|=1<<b
                adj[b]|=1<<a
        assert not banned&1
        for clique in cliques(adj[0]&~banned,adj,(0,)):
            stats['maximal']+=1
            low=[PS[i] for i in clique]
            for y in range(m):
                if not odd[y]:continue
                stats['tested']+=1
                if not projection(n,low,PS[y]):
                    stats['survivors']+=1
                    if stats['survivors']<=3:print('survivor',arcs,p,PS[y],low)

if __name__=='__main__':
    stats=Counter()
    for arcs in graph_reps():check(arcs,stats)
    print(stats)
    assert stats["graphs"]==565 and stats["survivors"]==0
