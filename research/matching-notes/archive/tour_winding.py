"""Third color indexed by arcs of a permutation across the first two."""
from itertools import permutations
from collections import Counter,defaultdict
def single(p):
    i=0
    for j in range(len(p)):
        i=p[i]
        if not i:return j==len(p)-1
    return False

def perms(n):
    for tail in permutations(range(1,n)):
        path=(0,)+tail
        p=[0]*n
        for i,x in enumerate(path):p[x]=path[(i+1)%n]
        if single([(x-1)%n for x in p]):yield tuple(p)

def tuples(p):
    """Perfect matchings with identity D, successor F, permutation G.
    For G tails in X use arcs from i to p[i], for F arcs from j to j+1.
    Track sizes b,a=G,F, c total winding."""
    n=len(p)
    def visit(i,A,B,W,X,Y):
        if i==n:
            assert W%n==0
            yield len(X),len(Y),W//n,X,Y
            return
        for j in (i,(i+1)%n,p[i]):
            if j in A:continue
            yield from visit(i+1,A|{j},B,W+(j-i)%n,X+(i,)*(j==p[i]),Y+(i,)*(j==(i+1)%n))
    yield from visit(0,set(),set(),0,(),())

def gaps(p):
    L=defaultdict(set)
    for b,a,c,x,y in tuples(p):
        L[c].add(b)
    return {k:s for k,s in L.items() if len(s)!=max(s)-min(s)+1}

if __name__=='__main__':
    for n in range(3,12,2):
        h=Counter()
        for j,p in enumerate(perms(n)):
            if j==10000:break
            g=gaps(p)
            if g and not h[1]:print(n,p,g,flush=True)
            h[bool(g)]+=1
        print(n,h,flush=True)
