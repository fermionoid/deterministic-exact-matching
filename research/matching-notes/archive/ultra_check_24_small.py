"""Exact necessary-condition search for complete bipartite graphs through 4+4 vertices."""
from itertools import permutations, combinations_with_replacement
from collections import Counter
from ultra_check_24_project import projection


def cliques(P, neighbours, C=(), X=0):
    if not P:
        if not X:yield C
        return
    u=((P|X)&-(P|X)).bit_length()-1
    todo=P&~neighbours[u]
    while todo:
        z=todo&-todo
        i=z.bit_length()-1
        yield from cliques(P&neighbours[i],neighbours,C+(i,),X&neighbours[i])
        P^=z
        X|=z
        todo^=z


def audit(n):
    perms=list(permutations(range(n)))
    L=len(perms)
    code=[sum(1<<(2*(n*i+j)) for i,j in enumerate(p)) for p in perms]
    alt=[sum(1<<((n-1)*i+j) for i,j in enumerate(p) if i<n-1 and j<n-1) for p in perms]
    normalized=[a^alt[0] for a in alt]
    sums={code[i]+code[j]+code[0]:[] for i,j in combinations_with_replacement(range(L),2)}
    for a,b in combinations_with_replacement(range(L),2):
        for z in range(L):
            key=code[a]+code[b]+code[z]
            if key in sums:sums[key].append((a,b,z))
    count=Counter()
    example=None
    for p in range(1,1<<((n-1)**2)):
        count['labels']+=1
        isodd=[bin(p&x).count('1')%2 for x in normalized]
        even=[a for a in range(L) if not isodd[a]]
        odd=[a for a in range(L) if isodd[a]]
        adj=[0]*L
        banned=0
        for a,b in combinations_with_replacement(even,2):
            if any(isodd[i] and isodd[j] for i,j,z in sums[code[a]+code[b]+code[0]]):
                if a==b:banned|=1<<a
            elif a!=b:
                adj[a]|=1<<b
                adj[b]|=1<<a
        assert not banned&1
        for c in cliques(adj[0]&~banned,adj,(0,)):
            count['maximal']+=1
            low=[perms[a] for a in c]
            for y in odd:
                count['tested']+=1
                if projection(n,low,perms[y]) is None:
                    count['survivors']+=1
                    if example is None:example=(p,low,perms[y])
    print(n,count,example)
    assert count["survivors"]==0
    return count


if __name__=='__main__':
    for n in range(2,5):audit(n)
