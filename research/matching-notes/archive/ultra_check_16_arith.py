"""Check every examined candidate on a further sample and signed packed minors."""
from collections import Counter
from functools import lru_cache
from itertools import product, combinations, permutations
from random import Random
from hole_pencil import Pencil, rank, squarefree, system_of_reps, coefficient
from ultra_check_16_oracle import Oracle, qrank, simple, common


class Audit(Pencil):
    def __init__(self,src,stats):
        super().__init__(src.n,src.E)
        self.src=src
        self.stats=stats
        self.old=None

    def fixture(self,v):
        x=super().fixture(v)
        row=self.src.coefficients(x)[v]
        assert simple(row[self.lo[v]-self.a:self.hi[v]-self.a+1])
        self.stats['fixtures']+=1
        self.step=-1
        return x

    def evaluate(self,x,required):
        self.step+=1
        out=super().evaluate(x,required)
        C=self.src.coefficients(x)
        L=self.b-self.a
        R=[[0]*(L+1) for i in self.V]
        for v in required:
            R[v]=C[v][:L+1]
            z=R[v][self.lo[v]-self.a:self.hi[v]-self.a+1]
            if not simple(z):
                assert out is None
                self.stats['loss' if not (z[0] and z[-1]) else 'multiple_root']+=1
                return None
        assert out==R
        self.stats['pass']+=1
        if self.old is None:
            self.stats['max_merge_step']=max(self.stats['max_merge_step'],self.step)
        if len(required)==len(self.D):
            d=len(common(R))-1
            assert rank(R)==qrank(R)==L+1-d
            if self.old is None:
                self.old=d
                self.stats['positive_defect']+=int(d>0)
            elif d<self.old:
                self.stats['strict_improvement']+=1
                self.old=d
            else:
                self.stats['failed_progress']+=1
        return out


def candidates():
    stats=Counter()
    rng=Random(161699)
    for i in range(240):
        n=rng.choice([3,5,7,9])
        P=list(range(n))
        rng.shuffle(P)
        E=[(u,v,c) for u,v in zip(P,P[1:]) for c in (0,1)]
        for a,b in combinations(P,2):
            if rng.random()<.18:
                E.append((a,b,rng.randrange(2)))
        if i%3:
            rng.shuffle(E)
        src=Oracle(n,E)
        s=Audit(src,stats)
        src.result(s.solve())
        assert s.old==0
    print('candidates',dict(sorted(stats.items())),flush=True)


def small_linear():
    stats=Counter()
    for n in range(1,5):
        perms=list(permutations(range(n)))
        for v in range(1<<(n*n)):
            A=[[((v>>(i*n+j))&1) for j in range(n)] for i in range(n)]
            truth=any(all(A[p[j]][j] for j in range(n)) for p in perms)
            try:
                M=system_of_reps(A)
            except AssertionError:
                assert not truth
            else:
                assert truth and set(M)==set(range(n)) and all(A[M[j]][j] for j in range(n))
            stats['support']+=1
    for n in range(1,7):
        for row in product(range(-2,3),repeat=n):
            assert squarefree(row)==simple(row)
            stats['squarefree']+=1
    rng=Random(16773)
    for _ in range(500):
        n=rng.randint(1,14)
        m=rng.randint(1,14)
        A=[]
        for j in range(n):
            off=rng.randrange(m+1)
            row=[0]*off+[rng.randint(-2**73,2**73) for _ in range(m-off)]
            if j and rng.random()<.28:
                row=[17*a-3*b for a,b in zip(rng.choice(A),rng.choice(A))]
            A.append(row)
        assert rank(A)==qrank(A)
        stats['rank']+=1
    print('linear',dict(stats),flush=True)


def packed():
    rng=Random(161616)
    stats=Counter()
    for i in range(80):
        n=rng.choice([3,5,7,9])
        E=[(v,v+1,rng.randrange(2)) for v in range(n-1)]
        for a,b in combinations(range(n),2):
            for j in range(rng.randrange(4)):
                E.append((b,a,rng.randrange(2)))
        rng.shuffle(E)
        x=[rng.choice([0,1,-1,2**133,-2**133,2**141-1,rng.randint(-1000,1000)]) for _ in E]
        if i%10==0:
            x=[0]*len(E)
        s=Pencil(n,E)
        bits,A=s.matrix(x)

        @lru_cache(None)
        def poly(V):
            if not V:
                return [1]
            u=V[0]
            terms=[0]*(1+len(V)//2)
            for j in range(1,len(V)):
                v=V[j]
                rest=V[1:j]+V[j+1:]
                for f,(a,b,c) in enumerate(E):
                    if {a,b}=={u,v}:
                        for t,value in enumerate(poly(rest)):
                            terms[t+c]+=(-1)**(j+1)*x[f]*value
            return terms

        for r in range(0,n,2):
            for V in combinations(range(n),r):
                digits=poly(V)
                actual=s.minor(V,A)
                assert max(map(abs,digits))<(1<<(bits-2))
                assert sum(a<<(bits*j) for j,a in enumerate(digits))==actual
                assert all(coefficient(actual,j,bits)==a for j,a in enumerate(digits+[0,0]))
                stats['subsets']+=1
                stats['negative']+=int(actual<0)
                stats['max_bits']=max(stats['max_bits'],abs(actual).bit_length())
    print('packed',dict(stats),flush=True)


if __name__=='__main__':
    candidates()
    small_linear()
    packed()
