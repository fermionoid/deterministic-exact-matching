from four_defects import *
from collections import Counter
from itertools import product


def test_pair(pairs,X,Y):
    x=covered(X)
    y=covered(Y)
    m=len(pairs)
    moves=list(route(pairs,X,Y))
    A=set(X)
    high=0
    backwards=False
    for h in moves:
        old=covered(A)
        A.symmetric_difference_update(h)
        assert X&Y<=A<=X|Y
        assert len(A)==len(X)
        z=covered(A)
        assert x&y<=z<=x|y
        assert len(z)==2*len(A)
        assert len(old^z)<=4
        assert odd(z,pairs)<=4
        high=max(high,odd(z,pairs))
        backwards|=bool((old^z)&(old^x))
    assert A==Y
    assert len(moves)<=8*(m+1)**2
    counts['paths']+=1
    counts['steps']+=len(moves)
    if backwards:counts['backtrack']+=1
    if high==4:counts['four']+=1


def random_matching(W):
    a=list(W)
    rng.shuffle(a)
    return {tuple(sorted(e)) for e in zip(a[::2],a[1::2])}


def general():
    for m in range(1,45):
        pairs=list(zip(range(0,2*m,2),range(1,2*m,2)))
        for _ in range(160):
            d=rng.randrange(m+1)
            y={v for a in rng.sample(pairs,d) for v in a}
            x={v for a in rng.sample(pairs,d) for v in a}
            if 0<d<m and rng.randrange(2):
                z=rng.choice([i for i in range(2*m) if i not in x])
                x.remove(rng.choice(sorted(x)))
                x.add(z)
            test_pair(pairs,random_matching(x),random_matching(y))


def pathmatch(n,d):
    for I in combinations(range(n-d),d):
        yield {(a+i,a+i+1) for i,a in enumerate(I)}


def allpairs(U):
    if not U:
        yield []
        return
    i=min(U)
    for j in sorted(U-{i}):
        for q in allpairs(U-{i,j}):yield [(i,j)]+q


def words():
    for m in range(1,5):
        for d in range(m+1):
            P=list(pathmatch(2*m,d))
            for pairs in allpairs(set(range(2*m))):
                yes=[Y for Y in P if not odd(covered(Y),pairs)]
                got,seen=search(pairs,d)
                assert (got is not None)==bool(yes)
                assert odd(seed(pairs,d),pairs)<=2
                counts['instances']+=1
                for Y in yes:
                    for X in P:
                        if odd(covered(X),pairs)<=2:test_pair(pairs,X,Y)
    for n in (20,66,120,300):
        for _ in range(15):
            s=''.join(rng.sample('+-'*(n//2),n))
            test_pair(*word(s))
    # Positive checks only. Joining the 280 symbols into one cycle permits a monotone route.
    for s in ['+'*7+'-'*5+'+'*3+'-'*5, ('+'*10+'-'*12+'+'*10+'-'*3)*7+'-'*35]:
        test_pair(*word(s))


def abstract():
    for n in range(1,10):
        for g in product(range(-1,2),repeat=n):
            if sum(g):continue
            for cut in (0,n,rng.randrange(n+1)):
                path=list(range(cut))
                cycles=[]
                while cut<n:
                    k=rng.randint(cut+1,n)
                    cycles.append(list(range(cut,k)))
                    cut=k
                opened=set()
                def changes(row):return sum(i!=j for i,j in zip(row,row[1:]))
                for op in schedule(path,cycles,g):
                    assert 1<=len(op)<=2
                    opened.symmetric_difference_update(op)
                    assert sum(g[i] for i in opened)==0
                    h=changes([True]+[i in opened for i in path]+[True])
                    h+=sum(changes([i in opened for i in c+[c[0]]]) for c in cycles)
                    assert h<=4
                assert len(opened)==n
                counts['schedule']+=1


if __name__=='__main__':
    rng=Random(349)
    counts=Counter()
    abstract()
    general()
    words()
    print(counts)
