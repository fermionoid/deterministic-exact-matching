"""Universal minimizer test over F2. No numerical optimization or third-party tools."""
from pathlib import Path
from hashlib import sha256
from types import SimpleNamespace
from collections import Counter,defaultdict
from itertools import combinations, product
from random import Random
import sys


def load():
    source=Path(__file__).with_name('trail_degree.py').read_bytes()
    expected='b5b741784da18954d55aa164b52727a49e38d62cb404ff506f27eca1acbffd6d'
    if sha256(source).hexdigest()!=expected:
        raise RuntimeError('trail_degree.py is not the fixed review version')
    ns={}
    exec(compile(source,'trail_degree.py','exec'),ns)
    return SimpleNamespace(**ns)


tr=load()
counts=Counter()


def brute(n,E):
    groups=defaultdict(list)
    for x in range(1<<len(E)):
        degree=[0]*n
        fee=0
        for i,(u,v,w) in enumerate(E):
            if (x>>i)&1:
                degree[u]+=1
                degree[v]+=1
                fee+=w
        T=tuple(i for i,a in enumerate(degree) if a%2)
        groups[T].append((fee,x))
    return {t:sorted(a) for t,a in groups.items()}


def update(basis,row):
    while row:
        pivot=row.bit_length()
        if pivot not in basis:
            basis[pivot]=row
            return True
        row^=basis[pivot]
    return False


def examine(n,E,ds,all_boundaries=True):
    groups=brute(n,E)
    counts['graphs']+=1
    counts['subsets']+=1<<len(E)
    P=tr.metric(n,E)
    for i in range(n):
        for j in range(n):
            T=tuple(sorted((i,j))) if i!=j else ()
            want=groups.get(T,[(None,None)])[0][1]
            assert P[i][j]==want,(E,i,j)
    m=len(E)
    for d in ds:
        monomials=[sum(1<<i for i in ids) for r in range(min(m,d)+1)
                   for ids in combinations(range(m),r)]
        targets=[tuple(i for i in range(n) if (mask>>i)&1) for mask in range(1<<n)]
        if not all_boundaries:
            targets=[t for t in targets if len(t)%2==0 and len(t)<=4]
        for T in targets:
            allowed=groups.get(T,[])
            expected={x for _,x in allowed}
            actual=set(tr.candidates(n,E,T,d))
            counts['instances']+=1
            assert actual<=expected,(n,E,T,d,'boundary error',actual-expected)
            pivots={}
            for fee,x in allowed:
                value=sum(1<<j for j,a in enumerate(monomials) if (a&x)==a)
                if update(pivots,value):
                    counts['mandatory rows']+=1
                    assert x in actual,(n,E,T,d,'lost mandatory minimizer',fee,x)
            if len(monomials)<=7:
                for coef in range(1<<len(monomials)):
                    def q(x):
                        return sum((coef>>j)&1 for j,a in enumerate(monomials) if (a&x)==a)%2
                    want=next(((f,x) for f,x in allowed if q(x)),None)
                    # Check the selected minima directly. solve is separately checked below.
                    got=min(((f,x) for f,x in allowed if x in actual and q(x)),default=None)
                    assert got==want
                    counts['explicit predicate minima']+=1
            if (len(T)%2==0 and d==max(ds) and len(T)<=2):
                coef=(1<<len(monomials))//3
                q=lambda x:sum((coef>>j)&1 for j,a in enumerate(monomials) if (a&x)==a)%2
                assert tr.solve(n,E,T,d,q)==next(((f,x) for f,x in allowed if q(x)),None)
                counts['solve calls']+=1


def small():
    for n in range(4):
        choices=[(u,v,w) for u in range(n) for v in range(u,n) for w in (0,1)]
        for m in range(4):
            for E in product(choices,repeat=m):
                examine(n,E,(0,1,2))
    print('ordered multigraphs',dict(counts),flush=True)
    counts.clear()
    for states in product([None,0,1],repeat=6):
        E=[(a,b,w) for (a,b),w in zip(combinations(range(4),2),states) if w is not None]
        examine(4,E,(0,1,2))
    print('simple on four vertices',dict(counts),flush=True)
    counts.clear()


def additional():
    rng=Random(770071)
    for j in range(88):
        n=rng.randrange(2,7)
        m=rng.randrange(4,10)
        E=[(rng.randrange(n),rng.randrange(n),rng.choice([0,0,1,2,17,(1<<257)+1,(1<<511)-1])) for _ in range(m)]
        examine(n,E,(0,1,2,3) if j<15 else (0,1,2),False)
    examine(8,[(i,i+1,0) for i in range(7)]+[(0,7,0)],(0,1))
    print('mixed and long weights',dict(counts),flush=True)


def edge_cases():
    E=[(0,0,1),(1,1,1)]
    print('two separated loops, AND, full/single',
          tr.solve(2,E,(),2,lambda x:x==3),
          tr.solve(2,E,(),2,lambda x:x==3,True))
    print('interpreter and recursion limit',sys.version.split()[0],sys.getrecursionlimit())
    if sys.getrecursionlimit()==1000:
        for name,run in [
            ('degree',lambda:tr.solve(1,[(0,0,0)],(),1000,lambda x:1)),
            ('terminals',lambda:next(tr.candidates(2000,[(i,i+1,0) for i in range(0,2000,2)],range(2000),0)))]:
            try:
                val=run()
            except RecursionError as ex:
                print(name,type(ex).__name__,str(ex))
            else:
                print(name,'completed',val)


if __name__=='__main__':
    edge_cases()
    small()
    additional()
