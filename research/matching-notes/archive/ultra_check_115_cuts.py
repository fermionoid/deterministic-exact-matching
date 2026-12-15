"""Small exhaustive tests of source rounds and the deterministic cut filter.
No workspace imports. A signed letter is one of the paired formal states.
"""
from itertools import combinations,product
from collections import Counter
from functools import lru_cache
from random import Random

stats=Counter()
examples={}
def words(n,first=1):
    if n==0:
        yield ()
        return
    for x in list(range(1,first+1))+list(range(-first+1,0)):
        for W in words(n-1,first+int(x==first)):
            yield (x,)+W

def template(n,seps):
    nxt=list(range(1,n+1))
    l=0
    for i in range(n):
        if seps>>i&1 or i==n-1:
            nxt[i]=l;l=i+1
    return nxt

def src(C,W,nxt,remaining):
    nodes={s for s in W if abs(s) in remaining}
    nodes|={-s for s in nodes}
    sources=set(nodes)
    for i,j in enumerate(nxt):
        if not (C>>i)&1 and abs(W[i]) in remaining and abs(W[j]) in remaining:
            sources.discard(W[j]);sources.discard(-W[i])
    return sources

def direct(C,W,nxt):
    R=frozenset(map(abs,W));L=[]
    while R:
        S=src(C,W,nxt,R)
        if not S:return None
        B=frozenset(map(abs,S))
        R=R-B;L.append(B)
    return L

def histories(C,W,nxt,weak=False):
    pred=[nxt.index(i) for i in range(len(nxt))]
    @lru_cache(None)
    def rec(R,previous):
        if not R:return 1
        eligible=[]
        for t in R:
            needed=[]
            for u in (t,-t):
                # Arc entering u from a forward predecessor, or the mirror
                # of a step leaving a position labeled -u.
                incoming=[abs(W[pred[i]]) for i,x in enumerate(W) if x==u and not(C>>pred[i])&1]
                incoming+=[abs(W[nxt[i]]) for i,x in enumerate(W) if x==-u and not(C>>i)&1]
                if any(x in R for x in incoming):continue
                needed.append(not previous or any(x in previous for x in incoming))
            if needed and (any(needed) if weak else all(needed)):eligible.append(t)
        total=0
        for h in range(1,len(eligible)+1):
            for T in combinations(eligible,h):
                B=frozenset(T)
                total+=rec(R-B,B)
        return total
    return rec(frozenset(map(abs,W)),frozenset())

def lex_key(C,n):return tuple(C>>i&1 for i in range(n))

def stream(C,W,nxt,rounds,prune=False):
    n=len(W)
    size=bin(C).count('1')
    seg=[]
    for i in range(n):
        seg.append(2*bin(C&((1<<i)-1)).count('1')+((C>>i)&1))
    # Even segment means a difference favors the alternative.
    equal=2*n+3
    @lru_cache(None)
    def close(R,a,b):
        R=set(R)
        for u,v in [(a,b),(-b,-a)]:
            if u==v or (v,u) in R:return None
            left={u}|{x for x,y in R if y==u}
            right={v}|{y for x,y in R if x==v}
            R.update(product(left,right))
        return frozenset(R)
    records={(0,equal,frozenset())}
    processed=set();taken=set()
    for B in rounds:
        processed.update(B)
        for i in reversed(range(n)):
            a,b=W[i],W[nxt[i]]
            if i in taken or abs(a) not in processed or abs(b) not in processed:continue
            taken.add(i)
            fresh=set()
            for count,d,R in records:
                for cut in [0,1]:
                    if count+cut>n:continue
                    e=d if cut==((C>>i)&1) else min(d,seg[i])
                    if prune and e<equal and e%2:continue
                    L=R if cut else close(R,a,b)
                    if L is not None:fresh.add((count+cut,e,L))
            records=fresh
        boundary={abs(W[i]) for i in range(n) if abs(W[i]) in processed and
                  (i not in taken or nxt.index(i) not in taken)}
        records={(c,d,frozenset((x,y) for x,y in R if abs(x) in boundary and abs(y) in boundary))
                 for c,d,R in records}
    assert len(taken)==n
    return tuple(not any(d<equal and d%2==0 and c<=b for c,d,R in records) for b in range(size,n+1))

def test(W,nxt,full):
    stats['templates']+=1
    n=len(W)
    feasible={C:direct(C,W,nxt) for C in range(1<<n)}
    feasible={C:H for C,H in feasible.items() if H is not None}
    for C,H in feasible.items():
        stats['acyclic cuts']+=1
        if full:
            assert histories(C,W,nxt)==1
            stats['unique histories']+=1
            if 'weak' not in examples and histories(C,W,nxt,True)>1:
                examples['weak']=(W,nxt,C,histories(C,W,nxt,True))
        size=bin(C).count('1')
        expected=tuple(max((D for D in feasible if bin(D).count('1')<=b),key=lambda D:lex_key(D,n))==C
                       for b in range(size,n+1))
        assert stream(C,W,nxt,H)==expected,(C,W,nxt,H,expected)
        stats['cap checks']+=len(expected)
        if 'prune' not in examples and stream(C,W,nxt,H,True)!=expected:
            examples['prune']=(W,nxt,C,expected,stream(C,W,nxt,H,True))

if __name__=='__main__':
    for n in range(1,5):
        for W in words(n):
            for sep in range(1<<(n-1)):
                test(W,template(n,sep),True)
    print("exhaustive to 4",stats,examples,flush=True)
    rand=Random(115190)
    for n in range(5,9):
        for _ in range(35):
            W=tuple(rand.choice([-1,1])*rand.randint(1,(n+1)//2) for _ in range(n))
            for j in set(map(abs,W)):
                if next(t for t in W if abs(t)==j)<0:W=tuple(-t if abs(t)==j else t for t in W)
            test(W,template(n,rand.randrange(1<<(n-1))),n<=6)
    print("including seeded cases",stats,examples)

