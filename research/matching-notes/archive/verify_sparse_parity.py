"""Exhaustive tests for Section 42. Enumerate every base and minimal size Z."""
from collections import Counter
from itertools import combinations,product
from random import Random

from mod_four import _blocks
from sparse_parity import sparse_parity,_phase


def check(n,E,count):
    adj = [[] for i in range(n)]
    for e,(i,j,w) in enumerate(E):
        adj[i].append(e)
    def visit(cols=0,M=(),s=0):
        if len(M)==n:
            yield M,s%4
        else:
            for e in adj[len(M)]:
                _,j,w = E[e]
                if not (cols>>j)&1:
                    yield from visit(cols|(1<<j),M+(e,),s+w)
    all_M = list(visit())
    residues = set(r for _,r in all_M)
    if not residues or len(residues)==4:
        return
    count['instances'] += 1
    for A,a in all_M:
        owner = {E[e][1]:i for i,e in enumerate(A)}
        arcs = [(u,owner[v],(w-E[A[u]][2])%4) for u,v,w in E]
        for k in range(n+1):
            found = False
            for Z in combinations(range(n),k):
                if _blocks(n,arcs,set(Z),4) is None:
                    continue
                found = True
                h = sparse_parity(n,E,A,Z)
                assert not any(h[e] for e in A)
                assert set(h)<={0,1}
                count[k] += 1
                for M,r in all_M:
                    value = sum(h[e] for e in M)
                    assert (value+a-r)%2==0 and value<=k*(4+6*k*k)
                    count['pairs'] += 1
            if found:
                break


def main():
    for b in range(1,15):
        S = {i for i in range(4) if b>>i&1}
        for t in range(4):
            assert (_phase(S)+t)%2==_phase({(i+t)%4 for i in S})
    count = Counter()
    check(0,[],count)
    for n,c in ((2,4),(3,2)):
        for state in product(range(-1,c),repeat=n*n):
            E = [(a//n,a%n,w) for a,w in enumerate(state) if w>=0]
            check(n,E,count)
    rng = Random(42042)
    for n in range(4,8):
        for _ in range(120):
            E = [(i,j,rng.randrange(-4,6)) for i in range(n) for j in range(n)
                 if rng.random()<.32 or i==j]
            i,j,w = rng.choice(E)
            E.append((i,j,w+1))
            check(n,E,count)
    # One loop through an arbitrarily long sequence of weight-0/2 choices.
    # The total odd offset keeps the reachable residues within {0,1,3}.
    n = 120
    E = ([(i,i,0) for i in range(n)] + [(0,1,1),(n-1,0,0)]
         +[(i,i+1,w) for i in range(1,n-1) for w in (0,2)])
    h = sparse_parity(n,E,range(n),[0])
    assert sum(h[:n])==0 and sum(h[n:])==1
    print(count, 'long path',n)


if __name__=='__main__':
    main()
