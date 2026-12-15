"""Independent direct alternating expansion and public/branch tests, Python 3.11."""
import math
import random
from collections import Counter
from itertools import combinations, islice
from functools import lru_cache
from sys import getrecursionlimit
import blue_pf as P
import blue_slots as S


def check(expr, *data):
    if not expr:
        raise AssertionError(data)


def expand(n, edges, p):
    # Enumerate actual paired words. Sign from removing the first pair.
    @lru_cache(None)
    def rec(left):
        if not left:
            return {(0,0,0):1}
        result = Counter()
        a = left[0]
        for x,y,F in edges:
            if min(x,y)!=a or max(x,y) not in left:
                continue
            b = max(x,y)
            sign = (-1)**(left.index(b)-1)
            rest = rec(tuple(t for t in left if t!=a and t!=b))
            for (slot,score,code),val in F.items():
                for (slot2,score2,code2),val2 in rest.items():
                    if slot & slot2 == 0:
                        r = code+code2
                        if p: r%=p
                        result[slot+slot2, score+score2, r]+=sign*val*val2
        return {k:v for k,v in result.items() if v}
    return rec(tuple(range(n)))


def pf_tests():
    rng=random.Random(8101)
    tests=0
    for n in range(11):
        for trial in range(12):
            raw=[]
            for a,b in combinations(range(n),2):
                for _ in range(rng.choices([0,1,2],weights=[5,4,1])[0]):
                    raw.append((a,b,[(rng.choice([0,0,1,2,3,4,5,6,7]),rng.randrange(4),
                                     rng.randint(-50,50)*(2**101 if trial%3==0 else 1),
                                     rng.choice([-2,-1,1,2,1<<130]))
                                    for _ in range(rng.randint(1,3))]))
            for p in [0,1,2,4,5,9,17]:
                E=[]
                for a,b,F in raw:
                    f=Counter()
                    for j,d,r,w in F:
                        f[j,d,r%p if p else r]+=w
                    E.append((a,b,dict(f)))
                want=expand(n,E,p)
                got=P.pf(n,E,p)
                check(got==want,n,E,p,want,got)
                tests+=1
    print("Pf direct expansion", tests)
    # Test actual Sparse limit, including an overrun reached only in products.
    F={(0,0,j):1 for j in range(8192)}
    check(P.pf(2,[(0,1,F)],0)==F)
    F[0,0,8192]=-1
    E=[(2*i,2*i+1,{(0,0,0):1,(0,0,1<<i):1}) for i in range(14)]
    for n,case in [(2,[(0,1,F)]),(28,E)]:
        try:
            P.pf(n,case,0)
        except P.WidthExceeded:
            continue
        raise AssertionError("sparse cap")
    print("sparse 8192, 8193 and product overrun verified")
    sieve=bytearray([1])*50001
    for i in range(2,math.isqrt(50000)+1):
        if sieve[i]:
            for j in range(i*i,50001,i): sieve[j]=0
    expected=[i for i in range(2,50001) if sieve[i]]
    check(list(islice(P.primes(),len(expected)))==expected)
    print("prime prefix",len(expected))


class Trace(S.Templates):
    def __init__(self,*args):
        super().__init__(*args)
        self.seen=[]
    def evaluate(self,job,p):
        try:
            ans=super().evaluate(job,p)
            self.seen.append((p,len(ans),max(ans,default=None)))
            return ans
        except P.WidthExceeded:
            self.seen.append((p,"overflow"))
            raise


def fallbacks():
    for k4 in (0,9):
        B=[(0,1),(0,3)]+[e for i in range(1,k4+1)
                           for e in combinations(range(4*i,4*i+4),2)]
        T=Trace(4+4*k4,B,[(1,2)],1)
        check(T.solve())
        print("YES K4 copies",k4,T.seen)
        if not k4:
            j,=T.jobs()
            print("n4 job",j,"mod 2,3",T.evaluate(j,2),T.evaluate(j,3))
            check(T.seen==[(1,0,None),(0,1,0),(2,0,None),(3,1,0)])
        else:
            check(T.seen[:2]==[(1,0,None),(0,"overflow")])
            check(T.seen[-1][1]>0)
    # Force only the exact branch to throw as if overflowed, without changing
    # any source files, to make a complete NO fallback small enough.
    class Forced(Trace):
        def evaluate(self,job,p):
            if not p:
                self.seen.append((0,"forced"))
                raise P.WidthExceeded
            return super().evaluate(job,p)
    T=Forced(4,[(0,1)],[(0,3)],1)
    check(not T.solve())
    print("forced NO",len(T.seen)-2,"prime passes, last",T.seen[-1])
    check([q[0] for q in T.seen]==[1,0]+list(islice(P.primes(),25)))
    # No PM can use the red edge 03 with blue edge 01.
    check(not S.decide(4,[(0,1,0),(0,3,1)],1))


def stack():
    # Avoid actually enumerating Catalan many shapes on interpreters with
    # unexpectedly high stack limits. Run this on CPython 3.11 defaults.
    print("stack limit",getrecursionlimit())
    if getrecursionlimit()!=1000: return
    n=1200
    try:
        val=S.decide(n,[(i,i+1,1) for i in range(0,n,2)],n//2)
    except RecursionError as e:
        import traceback
        print("all red unique PM",type(e).__name__,str(e),
              [(x.name,x.lineno) for x in traceback.extract_tb(e.__traceback__)[-3:]])
    else:
        check(val)


def no_cost():
    # Detect entry to the huge mandatory loop, without running the loop.
    for k,B in [
        (2,[(0,4),(0,5),(1,3),(2,5),(3,5)]),
        (3,[(0,1),(0,3),(0,4),(0,5),(1,4),(1,5),(2,4),(2,5),(3,5)])]:
        R=[(0,1),(0,3),(1,5)]
        E=B+R
        check(not any(len({v for i in H for v in E[i]})==6 and
                      sum(i>=len(B) for i in H)==k for H in combinations(range(len(E)),3)))
        T=S.Templates(6,B,R,k)
        jobs=list(T.jobs())
        A=math.factorial(k)*sum(math.prod(max(map(len,slot.values())) for slot in slots)
                                for _,slots in jobs)
        failed=[]
        for i,j in enumerate(jobs):
            check(not T.evaluate(j,1))
            try:
                check(not T.evaluate(j,0))
            except P.WidthExceeded:
                failed.append(i)
                if k==3: break  # one hard job certifies entry on this NO
        check(bool(failed))
        print("NO k, jobs, A, B, Q, hard indices checked",k,len(jobs),A,T.bound,
              2*A*T.bound+1,failed)


if __name__=="__main__":
    pf_tests()
    fallbacks()
    no_cost()
    stack()

