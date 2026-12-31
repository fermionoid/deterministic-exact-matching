"""A path with row i between columns i-1 and i. Chords are (i,j,c)."""
from itertools import permutations, product, combinations
from collections import deque,Counter
from functools import lru_cache
from random import Random

def interlace(h,es):
    A=sorted(i for i,j,c in es)
    B=sorted([h]+[j for i,j,c in es])
    return all(B[x]<i<=B[x+1] for x,i in enumerate(A))

def value(h,es):
    return h+sum(j+c-i for i,j,c in es)

def exact(n,E,h=0):
    by={}
    for m in range(len(E)+1):
        for es in combinations(E,m):
            if interlace(h,es):
                t=value(h,es)
                assert 0<=t<=n
                by.setdefault(t,es)
    return by

def next_step(n,h,r,e):
    i,j,c=e
    if (i>h)!=(r>0):return
    d=i+r-c
    if 0<=d<=n:return j,d-j

def sign_word(n,h,r,W):
    v=1
    for e in W:
        z=next_step(n,h,r,e)
        if z is None:return 0
        if r>0:v=-v
        h,r=z
    return v if not r else 0

def walk(n,E,h,t,memory=0,rule=0,history=()):
    # rule flags: 1 ban earlier holes and rows / repetitions
    # 2 the first removal meets no endpoint of the next memory chords
    # 4 all recent windows interlace (a conjectural variant)
    # 8 no immediate sign-changing swap
    # 16 ensure min and max at every current coordinate
    # 32 no immediate involution on any window up to the given size
    @lru_cache(None)
    def ok(g):
        b=exact(n,E,g)
        return (min(b),max(b))
    seen={(h,t-h,history)}
    q=deque([(h,t-h,history,())])
    while q:
        g,r,u,p=q.popleft()
        if not r:return p
        for e in E:
            i,j,c=e
            state=next_step(n,g,r,e)
            if state is None:continue
            if rule&2 and min(i,g+0.5)<=j+0.5<=max(i,g+0.5):continue
            if rule&1 and (any(a==i or b==j for a,b,d,l in u) or j in (h,g)):continue
            if rule&2 and any(min(a,l+0.5)<=min(i,j+0.5)<=max(a,l+0.5)
                              or min(a,l+0.5)<=max(i,j+0.5)<=max(a,l+0.5) for a,b,d,l in u):continue
            if rule&4 and u and not interlace(u[0][3],[z[:3] for z in u]+[e]):continue
            if rule&8 and u:
                a,b,d,l=u[-1]
                R=r+b+d-a
                z=next_step(n,l,R,e)
                if z and next_step(n,*z,(a,b,d)) and ((z[1]>0)!=(r>0)):continue
            if rule&16:
                x,y=ok(state[0])
                if not x<=sum(state)<=y:continue
            if rule&32 and u:
                # Compare all permutations that leave the last chord unchanged.
                # Discard if their signed sum is zero.
                z=tuple(y[:3] for y in u)+(e,)
                R=state[1]+sum(b+d-a for a,b,d in z)
                S=0
                for w in permutations(z[:-1]):
                    o=u[0][3];p0=R;b0=1
                    for e0 in w+(e,):
                        st=next_step(n,o,p0,e0)
                        if st is None:
                            b0=0;break
                        if p0>0:b0=-b0
                        o,p0=st
                    S+=b0
                if not S:continue
            v=(u+((i,j,c,g),))[-memory:] if memory else ()
            key=(*state,v)
            if key not in seen:
                seen.add(key)
                q.append((*key,p+(e,)))
    return

def test(n,memory=1,flags=3,limit=200000,h=0,rng=None):
    counter=Counter();examples={}
    count=0
    if rng is None:
        stars=(list(zip(range(1,n+1),js,cs)) for js in permutations(range(1,n+1)) for cs in product((0,1),repeat=n))
    else:
        stars=(list(zip(range(1,n+1),rng.sample(list(range(1,n+1)),n),[rng.randrange(2) for i in range(n)])) for _ in range(limit))
    for A in stars:
        E=[(i,j,c) for i,j,c in A if j!=i-c]
        b=exact(n,E,h)
        for t in range(1,n):
            p=walk(n,E,h,t,memory,flags)
            q=b.get(t)
            if p is None and q is None:k="true no"
            elif p is None:k="false no"
            elif q is None:k="false yes"
            elif len(p)<len(q):k="shorter"
            elif len(p)>len(q):k="longer"
            elif not interlace(h,p):k='bad minimum'
            else:k="true yes"
            counter[k]+=1
            if k not in examples:examples[k]=(E,t,p,q)
        count+=1
        if count>=limit:break
    print(n,memory,flags,counter,flush=True)
    for k,v in examples.items():
        if not k.startswith('true'):print(k,v,flush=True)

if __name__=="__main__":
    for f in (1,3,11,19):
        for n in range(3,8):test(n,1,f,2000,rng=Random(235))
