"""Round 91. Exact matching oracle and switches on contracted matching edges."""
from functools import lru_cache
from itertools import combinations, permutations
from random import Random
from collections import Counter

def graph(routes, n, private=True):
    # Each route is a sequence of oriented matching edges, coded by the first vertex.
    # private endpoint pairs ensure distinct original requests.
    D=[1<<(i^1) for i in range(2*n+4*len(routes)*private)]
    requests=[]
    for k,seq in enumerate(routes):
        if private:
            s=2*n+4*k
            seq=[s]+list(seq)+[s+3]
        requests.append((seq[0],seq[-1]^1))
        assert len({u//2 for u in seq})==len(seq)
        for x,y in zip(seq,seq[1:]):
            D[x^1] |= 1<<y
            D[y] |= 1<<(x^1)
    return D,requests

def matcher(D):
    @lru_cache(None)
    def solve(free):
        if not free:
            return True
        # remove forced matched pairs before memoizing more branches
        options=1<<len(D)
        while free:
            best=len(D)+1
            left=free
            while left:
                bit=left&-left
                left^=bit
                nb=D[bit.bit_length()-1]&free
                ct=nb.bit_count()
                if ct<best:
                    x,options,best=bit,nb,ct
                    if ct<2:
                        break
            if not options:
                return False
            free ^= x
            if best!=1:
                break
            free ^= options
        if not free:
            return True
        while options:
            v=options&-options
            options ^= v
            if solve(free^v):
                return True
        return False
    def can(requests):
        rm=set(v for r in requests for v in r)
        if len(rm)!=2*len(requests):
            return False
        return solve(((1<<len(D))-1)^sum(1<<u for u in rm))
    return can

def clique_routes(n,cycle,order,flip):
    pairs={q:i for i,q in enumerate(combinations(range(n),2))}
    rows=[]
    for i in range(n):
        L=sorted([j for j in range(n) if j!=i],key=lambda j:(j-cycle*i)%n)
        row=[]
        for j in L:
            pos=pairs[tuple(sorted((i,j)))]
            row.append(2*pos+int(i>j and flip))
        if order and i%2:
            row.reverse()
        rows.append(row)
    return rows,len(pairs)

def fano():
    lines=[[(i+j)%7 for j in (0,1,3)] for i in range(7)]
    rng=Random(9199)
    for _ in range(2000):
        rows=[]
        for L in lines:
            rng.shuffle(L)
            rows.append([2*x+rng.randrange(2) for x in L])
        yield rows

def search():
    for n in range(3,11):
        out=[]
        for cycle in (0,1):
            for order in (0,1):
                for flip in (0,1):
                    rows,N=clique_routes(n,cycle,order,flip)
                    D,rr=graph(rows,N)
                    can=matcher(D)
                    assert all(can([r]) for r in rr)
                    count=[sum(can(each) for each in combinations(rr,k)) for k in (2,3)]
                    out.append(tuple(count))
        print("clique",n,out)
    best=[(100,None),(100,None)]
    for rows in fano():
        D,rr=graph(rows,7)
        can=matcher(D)
        for h,k in enumerate((2,3)):
            ct=sum(can(each) for each in combinations(rr,k))
            if ct<best[h][0]:
                best[h]=ct,rows
    print("fano",best)

if __name__=="__main__":
    search()

