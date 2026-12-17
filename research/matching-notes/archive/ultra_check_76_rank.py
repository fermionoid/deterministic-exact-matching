"""All ordered 5-vertex DAGs. Direct path-footprint packing, no symbolic rank."""
from collections import Counter
from itertools import combinations, permutations, product

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b

def packings(n,E):
    # Each possible path, including the zero-length one at every vertex.
    out=[[] for _ in range(n)]
    for a,b in E:
        out[a].append(b)
    paths=[]
    def go(start,current,used):
        paths.append((1<<start,1<<current,used))
        for p in out[current]:
            go(start,p,used|(1<<p))
    for i in range(n):
        go(i,i,1<<i)
    pack={(0,0,0)}
    for s,t,z in paths:
        pack |= {(a|s,b|t,u|z) for a,b,u in pack if not u&z}
    ok={(a,b) for a,b,u in pack}
    # Unrestricted rank by taking subsets of available endpoint sets.
    size=1<<n
    rank=[[0]*size for i in range(size)]
    for a,b in ok:
        rank[a][b]=a.bit_count()
    for a in range(size):
        for b in range(size):
            for j in bits(a):
                rank[a][b]=max(rank[a][b],rank[a^(1<<j)][b])
            for j in bits(b):
                rank[a][b]=max(rank[a][b],rank[a][b^(1<<j)])
    return ok,rank

def main(n=5):
    arcs=list(combinations(range(n),2))
    number=Counter()
    antecedent=Counter()
    orderings={(a,b):list(permutations(bits(b))) for a in range(1<<n)
               for b in range(1<<n) if a.bit_count()==b.bit_count()>=2}
    mread={}
    # Patterns for distinct sources and distinct targets, allowing all source-target overlaps.
    for (a,b),perms in orderings.items():
        m=a.bit_count()
        for perm in perms:
            src=list(bits(a))
            eligible=[[(sum(1<<src[i] for i in I),sum(1<<perm[i] for i in I))
                       for I in combinations(range(m),d)] for d in range(m+1)]
            mread[a,b,perm]=eligible
    for code in range(1<<len(arcs)):
        E=[arcs[j] for j in bits(code)]
        ok,rank=packings(n,E)
        for (a,b,p),L in mread.items():
            m=a.bit_count()
            number['maps']+=1
            for d in range(2,m+1):
                number['tests']+=1
                if all(z in ok for z in L[d-1]) and all(z not in ok for z in L[d]):
                    antecedent[d]+=1
                    assert rank[a][b]<=d-1,(E,a,b,p,d,rank[a][b])
        # d=2 additional duplicate-side cases. Any obstruction has an inclusion
        # minimal rank >=2 set of at most 4 elements.
        singles=[z for z in ok if z[0].bit_count()==1]
        for m in (2,3,4):
            for L in combinations(singles,m):
                a=b=0
                for s,t in L:
                    a|=s
                    b|=t
                if a.bit_count()==m and b.bit_count()==m:
                    continue
                number['dups']+=1
                if rank[a][b]<2:
                    continue
                assert any(rank[u|v][x|y]>=2 for (u,x),(v,y) in combinations(L,2)),(E,L)
    print('DAGs',1<<len(arcs),'tests',dict(number),'premises',dict(antecedent))

if __name__=='__main__':
    main()
