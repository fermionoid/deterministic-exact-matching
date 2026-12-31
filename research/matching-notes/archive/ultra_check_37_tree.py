"""Crossing, circular elimination, unrestricted exact cover and the supplied constructor."""
from functools import lru_cache
from itertools import combinations
from collections import Counter
import random
import partition_chords as provided

def pairings(seq):
    if not seq:
        yield ()
        return
    for j in range(1,len(seq)):
        for P in pairings(seq[1:j]+seq[j+1:]):
            yield ((seq[0],seq[j]),)+P

def tree(P):
    if not P:return False
    E={(i,j) for i,(a,b) in enumerate(P) for j,(c,d) in enumerate(P) if a<c<b<d}
    if len(E)!=len(P)-1:return False
    reached={0}
    while True:
        extra={v for e in E if reached.intersection(e) for v in e}
        if extra<=reached:return len(reached)==len(P)
        reached.update(extra)

@lru_cache(None)
def elimination(word):
    n=len(word)
    if n==2:return True
    for j in range(n):
        if word[j]==word[(j+2)%n]:
            W=word[j:]+word[:j]
            if elimination(W[1:2]+W[3:]):return True
    return False

def assignment(P):
    W=[0]*(2*len(P))
    for i,(x,y) in enumerate(P):W[x]=W[y]=i
    return tuple(W)

def exact(P,C):
    k=len(P)
    @lru_cache(None)
    def ok(S):
        T=sorted(x for j,e in enumerate(P) if S>>j&1 for x in e)
        return all(C[x]==-C[y] for x,y in zip(T,T[1:]+T[:1]))
    @lru_cache(None)
    def go(S):
        if S==0:return True
        G=S
        while G:
            if G&S&-S and ok(G) and go(S^G):return True
            G=(G-1)&S
        return False
    F=(1<<k)-1
    proper=any(ok(G) and go(F^G) for G in range(1,F,2))
    return go(F),proper

def verify(P,C,names):
    W=assignment(P)
    word=[(names[i],s) for i,s in zip(W,C)]
    groups=provided.partition_chords(word)
    possible,proper=exact(P,C)
    assert (groups is not None)==possible
    if groups is not None:
        assert sorted(x for G in groups for x in G)==sorted(names)
        for G in groups:
            seq=[s for x,s in word if x in G]
            assert seq and all(x*y<0 for x,y in zip(seq,seq[1:]+seq[:1]))
    return proper

def representatives(n):
    for B in combinations(range(2*n),n):
        C=tuple(1 if i in B else -1 for i in range(2*n))
        if all(C>=tuple(k*s for s in A[i:]+A[:i])
               for A in (C,C[::-1]) for i in range(2*n) for k in (1,-1)):yield C

def main():
    assert provided.partition_chords([])==[]
    for seq in [[(0,1),(1,-1)],[(0,1),(0,0)],[(-1,1),(-1,-1)]]:
        try:provided.partition_chords(seq)
        except ValueError:pass
        else:raise AssertionError()
    R=random.Random(371)
    for n in range(1,7):
        C=(1,-1)*n
        counts=Counter()
        colors=list(representatives(n)) if n<6 else []
        for P in pairings(tuple(range(2*n))):
            T=tree(P)
            assert T==elimination(assignment(P))
            counts['pairings']+=1
            counts['tree']+=T
            names=R.sample(range(200),n)
            names[0]+=2**250
            if n<6:
                for A in colors:
                    proper=verify(P,A,names)
                    if A==C:assert T!=proper
                    counts['constructor']+=1
            else:
                proper=exact(P,C)[1]
                assert T!=proper
        print(n,dict(counts),flush=True)
    for n in (2,3,5,8,10):
        for j in range(100):
            W=R.sample(range(2*n),2*n)
            P=tuple(tuple(sorted(W[i:i+2])) for i in range(0,2*n,2))
            C=R.sample([1,-1]*n,2*n)
            if j%2:C[0]*=-1
            verify(P,C,R.sample(range(1000),n))
    print('arbitrary labels, unbalanced included',500)
if __name__=='__main__':main()
