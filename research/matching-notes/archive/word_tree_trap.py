"""Binary trees with permutation choices, coded by a double-occurrence word.
Each endpoint is (letter, 0 for an output and 1 for an input).
Gap letters are represented by their count unless an explicit word is asked for.
"""
from itertools import permutations
from collections import Counter
from double_word import dominoes

def parameters(h):
    n = 1 << h
    target = 2*n*(h+1)
    return n,target,2*target+3

def components(h):
    n,d,L = parameters(h)
    # R (0) sends an arc towards a child, C (1) sends it towards a parent.
    for i in range(n):
        for j in range(1,n):
            for b in range(2):
                yield (((b,i,2*j),1-b),((b,i,j),b),((b,i,2*j+1),1-b))
    for i in range(n):
        for j in range(n):
            yield (((1,j,n+i),1),((0,i,n+j),0))
    for i in range(n):
        yield (((0,i,1),1),((1,i,1),0))

def first(h):
    n,d,L = parameters(h)
    a = {}
    c = Counter()
    s = 0
    for part in components(h):
        if s:s+=L
        for letter,side in part:
            c[letter,side]+=1
            if letter not in a:
                s+=1
                a[letter]=s
    assert len(a)==2*n*(2*n-1)
    assert len(c)==2*len(a) and all(v==1 for v in c.values())
    for (b,i,j),val in a.items():
        assert val==a[b,0,j]+i*(2*(n-1)*L+2*(2*n-1))
    assert s==len(a)+(2*n*(n-1)+n*n+n-1)*L
    return s,a

def word(h):
    n,d,L=parameters(h)
    count,a=first(h)
    pos=[]
    for k,part in enumerate(components(h)):
        if k:
            for j in range(L):
                pos.extend((('g',k,j),('g',k,(j-1)%L)))
        pos.extend(letter for letter,side in part)
    assert len(pos)==2*count
    order={x:i+1 for i,x in enumerate(dict.fromkeys(pos))}
    assert len(order)==count and all(order[e]==a[e] for e in a)
    assert all(u!=v for u,v in zip(pos,pos[1:]))
    assert set(pos[::2])==set(pos[1::2])==set(pos)
    return pos,order

def chosen(h,pi):
    n,d,L=parameters(h)
    for i,j in enumerate(pi):
        for r in range(h+1):
            yield (0,i,(n+j)>>r)
            yield (1,j,(n+i)>>r)

def crossings(word,S):
    seen=set()
    start={}
    parity=0
    for j,u in enumerate(word):
        if u not in S:continue
        if u not in seen:
            start[u]=j
            seen.add(u)
        else:
            seen.remove(u)
            parity^=sum(start[x]>start[u] for x in seen)%2
    return parity

def sign_fast(pos,order,delete): # Fenwick inversion parity of the paired endpoints.
    F=[0]*(len(order)+1)
    phase=0
    for x in pos:
        if x in delete:continue
        i=order[x]
        p=i-1
        while p>0:
            phase^=F[p]
            p-=p&-p
        p=i
        while p<len(F):
            F[p]^=1
            p+=p&-p
    return phase

def verify(h):
    n,d,L=parameters(h)
    m,a=first(h)
    b=0
    while (h*(b+1)+1)**2 < n:b+=1
    assert (h*b+1)**2<n<= (h*(b+1)+1)**2
    print('height n target labels zero-through',h,n,d,m,b,flush=True)
    if h>2:return
    pos,order=word(h)
    parity=set()
    for pi in permutations(range(n)):
        u=set(chosen(h,pi))
        assert len(u)==d and len(dominoes(pos,u))==d
        sign=sign_fast(pos,order,u)
        if h==1:assert sign==crossings(pos,set(order)-u)
        parity.add(sign^(sum(x>y for i,x in enumerate(pi) for y in pi[i+1:])%2))
    assert len(parity)==1

def plus_parts(n):
    # Between odd row paths place one odd singleton. Each column path is
    # preceded by the mate of the corresponding singleton.
    for b in range(2):
        for i in range(n):
            # b=0 puts option positions at even zero-based locations,
            # b=1 at odd locations. b=0 ends with a singleton, so
            # b=1 starts with its mate.
            if b:yield (('s',i),)
            path=[]
            for j in range(n):
                if j:path.append(('p',i,j))
                path.append(('x',i,j) if not b else ('x',j,i))
            yield tuple(path)
            if not b:yield (('s',i),)

def verify_both(h):
    n,d,L=parameters(h)
    # This test is for n <= 4 only.
    full=d+2*n*(n-1)
    L=2*full+3
    parts=[tuple(x for x,b in part) for part in components(h)]+list(plus_parts(n))
    seq=[]
    for p,part in enumerate(parts):
        if p:
            for j in range(L):
                seq.extend((('g',p,j),('g',p,(j-1)%L)))
        seq.extend(part)
    order={x:i+1 for i,x in enumerate(dict.fromkeys(seq))}
    assert len(seq)==2*len(order) and all(u!=v for u,v in zip(seq,seq[1:]))
    assert set(order)==set(seq[::2])==set(seq[1::2])
    for i in range(n):
        for j in range(n):
            assert order['x',i,j]==order['x',0,0]+2*j+(2*n+2*L)*i
    assert len(order)==(4*n*n-2*n)+2*n*n+(3*n*n+3*n-1)*L
    phases=set()
    def inv(pi):
        return sum(x>y for i,x in enumerate(pi) for y in pi[i+1:])%2
    for pi in permutations(range(n)):
        p=set(chosen(h,pi))
        for sig in permutations(range(n)):
            deleted=p|{x for x in order if x[0] in ('x','p')}
            deleted-={('x',i,j) for i,j in enumerate(sig)}
            assert len(deleted)==full and len(dominoes(seq,deleted))==full
            phases.add(sign_fast(seq,order,deleted)^inv(pi)^inv(sig))
    assert len(phases)==1
    print('both n target labels',n,full,len(order),flush=True)

if __name__=='__main__':
    for h in (1,2,4,6,8):verify(h)
    for h in (1,2):verify_both(h)
