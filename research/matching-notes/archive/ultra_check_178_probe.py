"""Independent exact exhaustive test of balanced lift. Zero-based path vertices. Python 3.11."""
import sys
from itertools import product
from functools import lru_cache
from collections import Counter

def pairings(seq):
    if not seq:
        yield ()
    else:
        for j in range(1,len(seq)):
            for rest in pairings(seq[1:j]+seq[j+1:]):
                yield ((seq[0],seq[j]),)+rest

def line(n):
    return tuple((v,v+1,1-v%2) for v in range(2*n))

def completions(n,S,target):
    U = set(range(2*n+2))
    for a,b,c in S:
        U.remove(a); U.remove(b); target-=c
    if 2*n+1 in U:
        return False
    for a,b,c in line(n):
        if a in U:
            if b not in U: return False
            U.remove(a); U.remove(b); target-=c
    return not U and not target

def isminimal(n,S,r):
    for k in range(1<<len(S)):
        if k+1 < 1<<len(S) and completions(n,[e for i,e in enumerate(S) if k>>i&1],r):
            return False
    return True

def tally(n,S,r):
    # Determinant and permanent by Laplace expansion, each nonpath label used once.
    rows = [(v,t) for v in range(1,2*n) for t in range(n+2)]+[(0,n+1),(2*n,0),(2*n+1,r)]
    cols = [(v,t) for v in range(2*n+1) for t in range(n+1)]
    h=len(rows)
    assert len(cols)==h==(2*n+1)*(n+1)
    rowid = dict(zip(rows,range(h)))
    colid = dict(zip(cols,range(h)))
    inc=[[] for _ in range(2*h)]
    for k,(a,b,c) in enumerate(S+line(n)):
        bit=(1<<k) if k<len(S) else 0
        for v,w,sgn in ((a,b,1),(b,a,-1)):
            for t in range(n+1):
                i=rowid.get((v,t+c)); j=colid.get((w,t))
                if i is None or j is None:continue
                e=(i,j,sgn,bit)
                inc[i].append(e);inc[h+j].append(e)
    @lru_cache(None)
    def rec(R,C,U):
        if not R:return (1,1) if not U else (0,0)
        best=None
        for occ,off in ((R,0),(C,h)):
            while occ:
                x=occ&-occ;occ^=x
                opt=[e for e in inc[x.bit_length()-1+off] if ((not e[3]) or (e[3]&U)) and (R>>e[0]&1) and (C>>e[1]&1)]
                if not opt: return 0,0
                if best is None or len(opt)<len(best):best=opt
                if len(best)==1: break
            if len(best)==1: break
        tot=det=0
        for i,j,sgn,bit in best:
            rb=1<<i;cb=1<<j
            k,d=rec(R^rb,C^cb,U^bit)
            tot+=k
            if ((R&(rb-1)).bit_count()+(C&(cb-1)).bit_count())%2:sgn=-sgn
            det+=d*sgn
        return tot,det
    return rec((1<<h)-1,(1<<h)-1,(1<<len(S))-1)

def run(n,only_nonminimal=False):
    P=set(line(n))
    count=Counter()
    printed=set()
    for pairs in pairings(tuple(range(2*n+2))):
        for cs in product(range(2),repeat=n+1):
            r=sum(cs)
            if r==0 or r>n: continue
            M=tuple((*p,c) for p,c in zip(pairs,cs))
            S=tuple(e for e in M if e not in P)
            minimal=isminimal(n,S,r)
            if only_nonminimal and minimal:continue
            k,d=tally(n,S,r)
            if minimal:assert abs(d)==1,(n,M,k,d)
            cls='minimum' if minimal else 'no_lift' if not k else 'cancel' if not d else 'ok'
            count[cls]+=1
            if cls not in printed or (d==0 and ('simple',cls) not in printed and all(b-a!=1 for a,b,c in S if b!=2*n+1)):
                print(n,cls,M,S,r,k,d,flush=True)
                printed.add(cls)
                if all(b-a!=1 for a,b,c in S if b!=2*n+1):printed.add(('simple',cls))
    print(n,count,flush=True)
if __name__=='__main__':
    for num in sys.argv[1:]:
        run(abs(int(num)),int(num)<0)

