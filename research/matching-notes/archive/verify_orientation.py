"""Exact checks for the quadratic sign certificate. Standard Python 3."""
from collections import Counter
from itertools import combinations, product
from math import comb
from random import Random

from one_hit import probe
from orientation import certificate, solve_layer
from verify_one_hit import brute


def parity(edges, M):
    # Flatten all chosen endpoints. Permuting two edge blocks preserves parity.
    word = sum((sorted(edges[e][:2]) for e in M), [])
    return sum(x>y for i,x in enumerate(word) for y in word[i+1:]) % 2


def check(n, edges, h, stats):
    matchings = list(brute(edges,set(range(n))))
    for r in range(n//2+1):
        layer = [M for M in matchings if sum(edges[i][2] for i in M)==r]
        cert = certificate(n,edges,r,h)
        answer = solve_layer(n,edges,r,h)
        stats["tasks"] += 1
        stats[answer.status] += 1
        if cert is None:
            assert answer.status == "undecided"
            continue
        constant, mask = cert
        if layer:
            lo = min(sum(h[i] for i in M) for M in layer)
            for M in layer:
                if sum(h[i] for i in M) == lo:
                    assert (parity(edges,M)+sum((mask>>i)&1 for i in M))%2 == constant
            assert answer.status == "YES" and answer.witness in layer
            assert sum(h[i] for i in answer.witness) == lo
        else:
            assert answer.status == "NO"


def joined(t):
    return [(3*k+i, 6*t-1-3*((k+(i==j==1))%t)-j, int(i==j==0))
            for k in range(t) for i in range(3) for j in range(3)]


def obstruction():
    # Blue K3,3 with every edge subdivided twice. Extra cycles give
    # reachable red sums 0,1,8,9. The absent sum 4 looks like 0 modulo 4.
    n = 6
    e = []
    for u,v in product(range(3),range(3,6)):
        e.extend([(u,n,0),(n,n+1,0),(n+1,v,0)])
        n += 2
    for length, reds in ((16,8),(6,1)):
        for i in range(length):
            e.append((n+i, n+(i+1)%length, int(i%2==0 and i//2<reds)))
        n += length
    return n,e


def cubic_control():
    # A 24-vertex cubic block, with two distinguished extra edges e and f.
    block = []
    for i,j in product(range(3),repeat=2):
        x,y = 6+3*i+j,15+3*i+j
        new = 6+3*((i+1)%3)+(j+1)%3
        block.extend([(i,x,0),(x,y,0),(y,3+j,0),(y,new,int((i,j)==(0,2)))])
    port = 7
    states = {(int(port in M),sum(block[i][2] for i in M))
              for M in brute(block,set(range(24)))}
    assert states == set(product((0,1),repeat=2))
    t = 5
    edges = [(24*b+u,24*((b+(i==port))%t)+v,int(i==port or (c and b==0)))
             for b in range(t) for i,(u,v,c) in enumerate(block)]
    adj = [set() for _ in range(24*t)]
    for u,v,c in edges:
        adj[u].add(v)
        adj[v].add(u)
    seen, todo = {0}, [0]
    while todo:
        i = todo.pop()
        for j in adj[i]-seen:
            seen.add(j)
            todo.append(j)
    assert len(seen)==24*t and all(len(a)==3 for a in adj)
    assert all(len(a&b)<=1 for a,b in combinations(adj,2))
    # Each block has as many crossing edges in as out, hence a common bit.
    assert {t*d+f for d,f in states} == {0,1,5,6}
    answer = solve_layer(24*t,edges,4,list(range(len(edges))))
    assert answer.status=="undecided"
    print("connected cubic control",24*t,len(edges),"reachable 0,1,5,6",answer)


def main():
    stats = Counter()
    for codes in product((None,0,1), repeat=6):
        edges = [(u,v,x) for (u,v),x in zip(combinations(range(4),2),codes) if x is not None]
        check(4,edges,[0]*len(edges),stats)
    rng = Random(132612)
    for n in (6,8,10):
        for _ in range(30):
            edges = [(x,y,rng.randrange(2)) for x,y in combinations(range(n),2) if rng.randrange(2)]
            if edges:
                edges.append(edges[0])
            check(n,edges,[rng.randrange(3) for _ in edges],stats)
    for t in range(2,8):
        e = joined(t)
        h = [0]*len(e)
        if t<=5:
            count = Counter(sum(e[i][2] for i in M) for M in brute(e,set(range(6*t))))
        for r in range(t+1):
            assert probe(6*t,e,r,h) is None
            assert solve_layer(6*t,e,r,h).status == "YES"
            if t<=5:
                assert count[r] == comb(t,r)*(3**(t-r)+1)
        assert solve_layer(6*t,e,t+1,h).status == "NO"
    # Only multiples of 3 instead of every red sum. Stretch each red edge.
    e = []
    n = 24
    for u,v,c in joined(4):
        if not c:
            e.append((u,v,0))
        else:
            p = [u,n,n+1,n+2,n+3,v]
            n += 4
            e.extend((p[i],p[i+1],1-i%2) for i in range(5))
    assert solve_layer(n,e,5).status == "NO"
    assert solve_layer(n,e,6).status == "YES"
    # Dominated pairs make all inversions impossible for this assignment.
    k33 = [(i,j+3,0) for i,j in product(range(3),repeat=2)]
    assert solve_layer(6,k33,0).status == "undecided"
    assert solve_layer(6,k33,0,[(u-v)**2 for u,v,_ in k33]).status == "YES"
    n,e = obstruction()
    reachable = sorted(set(sum(e[i][2] for i in M) for M in brute(e,set(range(n)))))
    assert reachable == [0,1,8,9]
    assert solve_layer(n,e,4).status == "undecided"
    assert solve_layer(n,e,4,list(range(len(e)))).status == "undecided"
    print("small graphs",stats)
    print("joined K3,3, t=2..7, all layers passed; stretched graph r=5 NO and r=6 YES")
    print("negative control",n,len(e),reachable,solve_layer(n,e,4))
    cubic_control()


if __name__ == "__main__":
    main()
