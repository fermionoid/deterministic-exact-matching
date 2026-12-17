"""Directed red condition, all admissible interval operations, and spectra on small graphs."""
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import combinations,product
from random import Random
from ultra_check_130_family import e,pm

stats=Counter()
def threshold(n,R):
    # Bad sequence recursion. Keep unused vertices and bits still legal as y.
    adj=[0]*n
    for x,y in R:adj[x]|=1<<y;adj[y]|=1<<x
    @lru_cache(None)
    def bad(U,V):
        more=0
        X=U
        while X:
            a=X&-X;X-=a;i=a.bit_length()-1
            Y=adj[i]&V
            while Y:
                b=Y&-Y;Y-=b
                W=U^a^b
                more=max(more,1+bad(W,V&W&~adj[i]))
                if 2*more>=U.bit_count()-1:return more
        return more
    return max(2,bad((1<<n)-1,(1<<n)-1)+1)
def spectrum(n,R,B):
    t=threshold(n,R)
    T=defaultdict(list)
    for C in pm(n,R,B):
        vis=frozenset(x for x,c in C if c)
        T[len(vis)].append(vis)
    W=sorted(T)
    assert all(a+t>b for a,b in zip(W,W[1:]))
    for a in W:
        for b in W:
            for A in T[a]:
                d=min(len(A^X) for X in T[b])
                assert d<=8*t*t*(abs(a-b)+2*t*(t-1))
    stats['graphs']+=1
    stats['instances_with_PM']+=bool(W)
    stats['tight_gap']+=any(b-a==t-1 for a,b in zip(W,W[1:]))
    return t
def perfect(M,n):
    return len(M)==n//2 and len({y for x,c in M for y in x})==n
def red(M):return sum(c for _,c in M)
def moves(C,c,R,off,t):
    n=len(C);A=[(e(C[i],C[(i+1)%n]),c[i]) for i in range(n)]
    M=set(A[off::2]);N=set(A[1-off::2])
    assert perfect(M,n) and perfect(N,n)
    s=[a*(1 if i%2==off else -1) for i,a in enumerate(c)]
    h=[0]
    for x in s:h.append(h[-1]+x)
    choices=[]
    for i,j in combinations(range(n),2):
        if s[i]!=s[j] or not s[i]:continue
        positive=s[i]>0
        chord=e(C[i+1],C[j]) if positive else e(C[i],C[(j+1)%n])
        if chord not in R:continue
        removed=set(A[i+1:j:2] if positive else A[i:j+1:2])
        add=set() if positive and j==i+2 else M.intersection(A[i+1:j])
        add.add((chord,1))
        assert removed<=N
        H=(N-removed)|add
        assert perfect(H,n) and red(H)-red(N)==h[j]-h[i]
        if not positive:assert H&M
        if any(s[k]==s[i] for k in range(i+1,j)):assert H&M
        if positive and j==i+2 and c[i+1]:
            assert H==N
            stats['positive_noop']+=1
        if positive and j==i+2 and not c[i+1]:
            assert not H&M and red(H)==red(N)+1
            stats['parallel_single']+=1
        if not positive and j-i==n-2:
            assert H-{(chord,1)}<=M and len(H&M)>=n//2-1
            if (chord,1) in M:
                assert H==M
                stats['negative_closing_M']+=1
            else:
                stats['negative_closing_parallel']+=1
        choices.append((i,j,removed,add))
        stats['moves']+=1
    # Both sides can share a segment boundary vertex, including the cut at 0.
    for (i,j,U,F),(k,l,V,G) in combinations(choices,2):
        if j>=k:continue
        assert not U&V
        H=(N-U-V)|F|G
        assert perfect(H,n) and red(H)-red(N)==h[j]-h[i]+h[l]-h[k]
        stats['disjoint']+=1
        stats['boundary']+=j+1==k or (i==0 and l==n-1)
    start=0
    for end in range(1,n+1):
        delta=h[end]-h[start]
        if abs(delta)!=t:continue
        sigma=1 if delta>0 else -1
        assert any(start<=i<j<end and s[i]==sigma and
                   1<=sigma*(h[j]-h[i])<t for i,j,_,_ in choices)
        stats['complete_segments']+=1
        start=end
def run():
    C=tuple(range(4));E=list(combinations(C,2))
    for a in product(range(4),repeat=6):
        R={x for x,d in zip(E,a) if d&1};B={x for x,d in zip(E,a) if d&2}
        t=spectrum(4,R,B)
        for c in product(range(2),repeat=4):
            if all(e(i,(i+1)%4) in (R if c[i] else B) for i in C):
                for off in (0,1):moves(C,c,R,off,t)
    print('Doubled K4 subgraphs',stats,flush=True)
    C=tuple(range(6));P=[e(i,(i+1)%6) for i in C]
    Q=sorted(set(combinations(C,2))-set(P))
    for c in product(range(2),repeat=6):
        F={a for a,b in zip(P,c) if b}
        B=set(P)-F
        for A in product(range(2),repeat=len(Q)):
            R=F|{x for x,b in zip(Q,A) if b}
            t=spectrum(6,R,B)
            for off in (0,1):moves(C,c,R,off,t)
    print('6-vertex cycles + red chords',stats,flush=True)
    rng=Random(130)
    for n in (8,10,12):
        C=tuple(range(n));P=[e(i,(i+1)%n) for i in C]
        for z in range(400):
            c=[rng.randrange(2) for _ in C]
            R={x for x in combinations(C,2) if rng.randrange(4)<2}|{x for x,b in zip(P,c) if b}
            B=set(P)
            t=threshold(n,R)
            for off in (0,1):moves(C,c,R,off,t)
    print('including extra local tests',stats,flush=True)
if __name__=='__main__':run()

