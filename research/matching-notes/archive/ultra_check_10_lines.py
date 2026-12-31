"""Adversarial five pairwise-intersecting alternating cycles. No dependency on other scripts."""
from itertools import combinations,permutations,product
from collections import Counter
from functools import reduce
from operator import xor


def pm(n,E):
    adj=[[] for _ in range(n)]
    for j,(u,v) in enumerate(E):
        adj[u].append((v,j))
        adj[v].append((u,j))
    def visit(live):
        if not live:
            yield 0
            return
        v=(live&-live).bit_length()-1
        for u,j in adj[v]:
            if live>>u&1:
                for m in visit(live^(1<<v)^(1<<u)):
                    yield m|(1<<j)
    return list(visit((1<<n)-1))


def separator(D):
    # Solve dot(x,p)=1 for every difference x.
    basis={}
    for x in D:
        a=(x<<1)|1
        while a>1:
            j=a.bit_length()-1
            if j not in basis:
                basis[j]=a
                break
            a^=basis[j]
        if a==1:
            return None
    p=1
    for i,row in sorted(basis.items()):
        if bin(p&row).count('1')%2:
            p|=1<<i
    return p>>1


def run():
    V=list(combinations(range(5),2))
    lines=[[j for j,t in enumerate(V) if i in t] for i in range(5)]
    orders=[[(a,)+t for t in permutations(other) if t[0]<t[-1]] for a,*other in lines]
    orders[0]=orders[0][:1]
    hist=Counter()
    for plan in product(*orders):
        for switches in range(64):
            E=[(2*i,2*i+1) for i in range(10)]
            for i,order in enumerate(plan):
                points=[2*j+int(i==V[j][1] and j>=4 and (switches>>(j-4))%2) for j in order]
                E.extend((u,v^1) for u,v in zip(points,points[1:]+points[:1]))
            D=[x^1023 for x in pm(20,E) if x!=1023]
            if any(a&b&1023==0 for a,b in combinations(D,2)):
                hist['disjoint']+=1
                continue
            p=separator(D)
            if p is not None:
                print('found',E,p,D)
                return
            hist['pairwise only']+=1
    print(hist)


if __name__=='__main__':
    run()
