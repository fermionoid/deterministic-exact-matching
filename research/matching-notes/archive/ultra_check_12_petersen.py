"""Independent enumerations on the Petersen graph. Only Python stdlib."""
from itertools import combinations, product
from collections import Counter

def cycle(t):
    return {(min(i,j),max(i,j)) for i,j in zip(t,t[1:]+t[:1])}

E=sorted(cycle([0,1,2,3,4])|cycle([5,7,9,6,8])|{(i,i+5) for i in range(5)})
def name(e):return ''.join(map(str,e))
def mask(s):return sum((1<<j) for j,b in enumerate(s) if b)
def bits(x):return bin(x).count('1')


def patterns(degree,exclude=None):
    """Degree-limited multiset enumeration. A double edge can be used twice."""
    d=list(degree)
    allowed=[e for e in E if e!=exclude]
    r=[]
    def rec(start):
        if not any(d):
            yield tuple(r)
            return
        u=next(i for i,k in enumerate(d) if k)
        for i in range(start,len(allowed)):
            a,b=allowed[i]
            if a>u:break
            if a!=u or not d[b]:continue
            d[u]-=1;d[b]-=1
            r.append((u,b))
            yield from rec(i)
            r.pop()
            d[u]+=1;d[b]+=1
    return list(rec(0))


def pins():
    for a,b in combinations(range(10),2):
        for da,db in [(0,0),(0,2),(2,0),(2,2)]:
            d=[1]*10
            d[a]=da;d[b]=db
            A=patterns(d)
            if da==db==0:
                assert len(A)==2
            elif da+db==2:
                v=a if da else b
                if (a,b) in E:
                    assert len(A)==2
                else:
                    assert len(A)==3
                    for M in A:
                        pin={e for e in M if v in e}
                        assert len(pin)==2 and sum(pin<=set(N) for N in A)==1
            elif (a,b) not in E:
                assert len(A)==4
                for M in A:
                    assert any(sum({e for e in M if v in e}<=set(N) for N in A)==1
                               for v in (a,b))
                if (a,b)==(0,2):
                    pairs={(''.join(str(u+v) for u,v in M if u==0),
                            ''.join(str(u+v-2) for u,v in M if 2 in (u,v))) for M in A}
                    assert pairs=={('14','37'),('15','37'),('45','13'),('45','17')}
            else:
                q=[M for M in A if (a,b) not in M]
                assert len(A)==7 and len(q)==1
                R=patterns([1]*10)
                for M in A:
                    if M==q[0]:continue
                    w=list(M);w.remove((a,b))
                    assert tuple(w) in R
                pin=[e for e in q[0] if a not in e and b not in e]
                assert len(pin)==2 and not any(set(pin)<=set(N) for N in R)
                if (a,b)==(0,1):assert set(map(name,pin))=={'38','79'}
    for a in range(10):
        d=[1]*10;d[a]=3
        assert len(patterns(d))==2
    print('190 signed degree cases OK (including double edges)')


def exits():
    # Remove o. The remaining positions incident to o become exits.
    for o in range(10):
        T={u+v-o for u,v in E if o in (u,v)}
        W=set(range(10))-T-{o}
        ring={e for e in E if set(e)<=W}
        assert len(T)==3 and len(ring)==6
        for t in T:
            opposite={u+v-t for u,v in E if t in (u,v) and o not in (u,v)}
            assert len(opposite)==2
            def neighbors(z):
                return {a+b-z for a,b in ring if z in (a,b)}
            x,y=opposite
            assert y not in neighbors(x) and not neighbors(x)&neighbors(y)
            triples=patterns([int(i in W) for i in range(10)])
            singles=patterns([int(i not in {o,t}) for i in range(10)])
            assert len(triples)==len(singles)==2
            for m in triples:
                good=[e for e in m if all(e not in z for z in singles)]
                assert len(good)==1 and sum(good[0] in z for z in triples)==1
    print('30 singled exits in Petersen-minus-vertex OK')


def branch():
    A={}
    for u,v in product(range(3),repeat=2):
        A[u,v]=patterns([u,v]+[1]*8,(0,1))
    expected={
        (0,0):['23 49 57 68','27 34 58 69'],
        (1,1):['04 12 38 57 69','04 16 23 58 79','05 12 34 68 79','05 16 27 38 49'],
        (2,0):['04 05 23 68 79','04 05 27 38 69'],
        (0,2):['12 16 34 58 79','12 16 38 49 57'],
        (2,2):['04 05 12 16 38 79']}
    for k,B in A.items():
        assert [' '.join(map(name,M)) for M in B]==expected.get(k,[]),(k,B)
    for k in [(2,0),(0,2)]:
        for m in A[k]:
            if k==(2,0):
                pin={(0,4), (6,8) if (6,8) in m else (2,7)}
                assert [z for B in A.values() for z in B if pin<=set(z)]==[m]
            assert any(all(z==m or not set(q)<=set(z) for B in A.values() for z in B)
                       for q in combinations(m,2))
    pm=patterns([1]*10)
    assert len(pm)==6
    mm=[mask(e in z for e in E) for z in pm]
    rows={k:[mask(e in z for e in E) for z in B] for k,B in A.items()}
    h=Counter()
    for p in range(1<<len(E)):
        def label(r):return bits(p&r)%2
        if len(set(map(label,mm)))>1:continue
        ref=label(rows[0,0][0])
        def relative(k):return tuple(label(z)^ref for z in rows[k])
        x,y=relative((2,0))
        assert relative((0,2))==(x,y)
        assert relative((2,2))==(x^y,)
        assert relative((0,0))==(0,0)
        assert len(set(relative((1,1))))==1
        h[x,y]+=1
    print('label vectors on 15 edges constant on ordinary matchings:',dict(h))
    # The six perfect matchings sum to zero mod 2, so five equations
    # asserting equality with a reference are not all independent.
    assert sum(h.values())==2048


if __name__=='__main__':
    pins()
    exits()
    branch()
