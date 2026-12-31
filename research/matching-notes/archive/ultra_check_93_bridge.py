"""Round 93. Verify the two-odd-sides examples, and exhaust all edge colourings on 5,6 indices."""
from itertools import combinations
from functools import lru_cache
from collections import Counter


def graph(n,first):
    # i and n+i are the terminals, 2n+i and 3n+i are their private mates.
    # 4n and 4n+1 are joined by the unique bridge.
    edges=[]
    for j in range(2*n):
        edges.extend([(j,j+2*n),(j+2*n,4*n+(j//n))])
    for a,b in combinations(range(n),2):
        h=2*n if (a,b) in first else 3*n
        edges.append((a+h,b+h))
    edges.append((4*n,4*n+1))
    return edges,[(i,i+n) for i in range(n)]


def matching_counts(n,edges,requests):
    A=[set() for _ in range(n)]
    for u,v in edges:
        A[u].add(v)
        A[v].add(u)
    @lru_cache(None)
    def count(free):
        if not free:
            return 1
        v=min(free,key=lambda t:len(A[t]&free))
        return sum(count(free-{v,w}) for w in free&A[v])
    for k in range(len(requests)+1):
        yield {q:count(frozenset(range(n))-{v for j in q for v in requests[j]})
               for q in combinations(range(len(requests)),k)}


def colouring(n):
    pairs=list(combinations(range(n),2))
    triples=[sum(1<<pairs.index(e) for e in combinations(t,2)) for t in combinations(range(n),3)]
    good=[s for s in range(1<<len(pairs)) if all(s&t not in (0,t) for t in triples)]
    print("colourings",n,len(good))
    return len(good)


if __name__=="__main__":
    n=5
    C={(0,1),(1,2),(2,3),(3,4),(0,4)}
    edges,requests=graph(5,C)
    assert len(edges)==31
    answer=list(matching_counts(22,edges,requests))
    for k,a in enumerate(answer):
        print(k,Counter(a.values()))
    assert all(set(t.values())=={v} for t,v in zip(answer,[1,1,0,2,1,25]))
    assert colouring(5)==12 and colouring(6)==0
    # Dense matrices for the cancellations example. Work with 2 times G.
    from fractions import Fraction
    for n in range(1,16):
        G=[[Fraction(2 if i==j else (1 if i<j else 4)) for j in range(n)] for i in range(n)]
        det=1
        for i in range(n):
            pivot=next((j for j in range(i,n) if G[j][i]),None)
            if pivot is None:
                det=0
                break
            if pivot!=i:
                G[i],G[pivot]=G[pivot],G[i]
                det=-det
            det*=G[i][i]
            for j in range(i+1,n):
                z=G[j][i]/G[i][i]
                G[j]=[a-z*b for a,b in zip(G[j],G[i])]
        assert det==Fraction(4-(-2)**n,3)
    print("integer determinant formula, n=1..15, verified")

