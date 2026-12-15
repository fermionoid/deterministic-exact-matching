"""Check the word with a direct physical graph enumerator, no main-line tests."""
from collections import defaultdict,Counter
from random import Random
from itertools import permutations,combinations
import one_orbit as orb

def onecycle(p):
    x=0;left=set(range(len(p)))
    while x in left:
        left.remove(x);x=p[x]
    return not x and not left
def tours():
    c=Counter()
    for n in range(1,9):
        for p in permutations(range(n)):
            odd=sum(p[i]>p[j] for i,j in combinations(range(n),2))%2
            try:q=orb.tour(p)
            except ValueError:
                assert odd;c['odd']+=1;continue
            assert not odd and sorted(q)==list(range(n)) and onecycle(q) and onecycle([p.index(j) for j in q])
            c['even']+=1
    print('tour results',c)
def orig(n,E,r):
    if n%2 or n>2*len(E):return set()
    return {C for C in combinations(range(len(E)),n//2) if len(set(x for i in C for x in E[i][:2]))==n and sum(E[i][2]for i in C)==r}
def orig_bip(n,E):
    if n>12:return True
    return any(all((s>>x^s>>y)&1 for x,y,b in E if x!=y)for s in range(1<<n))
def one_orbit(word):
    # Follow alternating D,F edges directly on physical positions, not on components.
    assert word[0]==word[-1] and len(word)%2==0
    assert all(x!=y for x,y in zip(word,word[1:]))
    first={};mate={}
    for i,x in enumerate(word):
        if x in first:
            k=first[x];assert k not in mate
            mate[i]=k;mate[k]=i
        else:first[x]=i
    assert len(first)*2==len(word)==len(mate)
    assert set(first)==set(range(len(first)))
    seen=set();i=0
    while i not in seen:
        seen.add(i);i=mate[i] if len(seen)%2 else i^1
    assert not i and len(seen)==len(word)
    return mate
def reduce_gaps(W,blue):
    V=W.word
    base=V[0];p=1;U=set();nrows=Counter();gap_id=base+1
    while True:
        # Check that every block is a separate alternating F,D path covering all its points.
        stop=p+2*W.gap
        assert p%2==1
        assert all(V[p+2*j]==gap_id+j and blue[p+2*j]==p+2*((j+1)%W.gap)+1 for j in range(W.gap))
        i=p;seen=set()
        while p<=i<stop:
            assert i not in seen
            seen.add(i);i=blue[i] if len(seen)%2 else i^1
        assert i==stop and len(seen)==2*W.gap
        gap_id+=W.gap;p=stop
        if p==len(V)-1:break
        q=p
        while V[q]<base:
            U.add(q);q+=1
        assert q-p in (2,4)
        nrows[q-p]+=1;p=q
    assert gap_id==W.size
    assert all(blue[x] in U for x in U)
    return U,nrows

def physical(W,B,U):
    # Iterative exact search after removing only the outer gaps and anchor.
    # Drop any component if not needed? No: even the auxiliary long cycles remain.
    Wd=W.word;P=[(U,0,frozenset())]
    while P:
        V,r,D=P.pop()
        if r>W.d:continue
        if not V:
            if r==W.d:yield D
            continue
        x=min(V,key=lambda i:(B[i] in V)+(i-1 in V)+(i+1 in V))
        if B[x] in V:P.append((V-{x,B[x]},r,D))
        for y in (x-1,x+1):
            if y in V:P.append((V-{x,y},r+1,D|{Wd[x],Wd[y]}))

def check(n,E,r,C):
    M=orig(n,E,r)
    W=orb.build_orbit(n,iter(E),r)
    B=one_orbit(W.word)
    U,nrows=reduce_gaps(W,B)
    assert W.gap==2*W.d+3 and W.d%2==0
    bip=all((i^j)&1 for i,j in B.items())
    if orig_bip(n,E):assert bip
    if bip:
        p,t=W.permutation()
        assert p[0]==len(p)-1 and onecycle(p) and all(v not in (i,i-1)for i,v in enumerate(p))
    lifted={W.lift(reversed(ids)):ids for ids in M}
    assert len(lifted)==len(M)
    J=list(physical(W,B,U))
    assert len(J)==len(M) and set(J)==set(lifted)
    for D in J:
        assert len(D)==W.d and W.project(D)==lifted[D]
        if bip:
            X=[i for i,k in enumerate(W.word[::2]) if k not in D]
            assert W.project_positions(X)==lifted[D]
            assert sum(p[i]-i for i in X)==W.d-W.core.instance.n//2
    old=W.core.instance.n*(2*W.core.instance.q+1)
    assert nrows[4]==len(W.core.instance.edges)
    # New letters up to the anchor come in chains of length d+1, plus optional d+2.
    extra=W.word[0]-old
    fix=(extra%(W.d+1))!=0
    assert not fix or extra>=W.d+2
    C[bip,fix]+=1
    C['solutions']+=len(M)
    C['max word']=max(C['max word'],len(W.word))

def test():
    tours()
    C=Counter()
    cases=[(0,[],0),(0,[],1),(10**100,[],0),(1,[(0,0,1)],0),
        (4,[(0,1,0),(0,2,1),(0,3,1)],1),
        (2,[(0,0,0),(1,0,1),(0,1,1),(1,1,1)],1),
        (4,[(0,1,1),(1,2,1),(0,2,0),(2,3,0)],1),
        (6,[(i,3+j,int(i!=j))for i in range(3)for j in range(3)],1)]
    rand=Random(158)
    for n in (2,4,6):
        for _ in range(16):
            E=[(i,i+1,rand.randrange(2))for i in range(0,n,2)]
            E.extend((rand.randrange(n),rand.randrange(n),rand.randrange(2)) for j in range(rand.randrange(6)))
            rand.shuffle(E);cases.append((n,E,rand.randrange(n//2+1)))
    for f in cases:check(*f,C)
    print('cases',len(cases),C)
if __name__=='__main__':test()
