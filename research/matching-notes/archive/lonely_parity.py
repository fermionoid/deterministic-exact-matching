"""Test when one matching alone is separated by an F2-linear label."""
from itertools import combinations
from paired_minors_search import Case
from root_zone import reduce,parity,sig
from random import Random

def rare(g,M):
    A=g.pm[0][1]
    if A==M:A=g.pm[1][1]
    B={}
    for w,x in g.pm:
        if x!=M:
            u=reduce(x^A,B)
            if u:B[u.bit_length()]=u
    y=reduce(M^A,B)
    if y:return sig(y,B)

def force(g,M):
    others=[x for w,x in g.pm if x!=M]
    for k in range(1,len(g.E)+1):
        for h in combinations([e for e in range(len(g.E)) if M>>e&1],k):
            t=sum(1<<i for i in h)
            if all(x&t!=t for x in others):return k
def perms(T):
    if not T:
        yield ()
        return
    for j in range(1,len(T)):
        for P in perms(T[1:j]+T[j+1:]):
            yield ((T[0],T[j]),)+P

def path_tests(n,limit=20000):
    rng=Random(2024+n)
    hist={}
    examples={}
    def gen():
        if n<=12:yield from perms(list(range(n)))
        else:
            u=list(range(n))
            for i in range(limit):
                rng.shuffle(u)
                yield tuple(zip(u[::2],u[1::2]))
    for P in gen():
        E=[(i,j,0) for i,j in P]+[(i,i+1,0) for i in range(n-1)]
        M=(1<<(n//2))-1
        g=Case(n,E)
        p=rare(g,M)
        if p is not None:
            l=force(g,M)
            hist[l]=1+hist.get(l,0)
            if l>1 and l not in examples:
                print(n,l,P,p,flush=True)
                examples[l]=P
        g.rec.cache_clear()
    print(n,hist,flush=True)
if __name__=="__main__":
    for n in range(4,19,2):path_tests(n,1000)
