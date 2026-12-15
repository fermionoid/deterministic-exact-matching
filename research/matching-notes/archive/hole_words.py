"""Compare the words of matched terms in the two branches on an alternating path."""
from check_hole_characters import oracle
from hole_characters import Transfer
from functools import lru_cache
from collections import Counter
from random import Random
from itertools import permutations

def app(n,chords,expl=False):
    F=Transfer(n,chords)
    @lru_cache(None)
    def word(v,t,k,x):
        if not k:
            assert v==2*t
            return ()
        assert not (F.dual[v]&x)
        d=1 if v%2==0 and t>v//2 else -1
        mid=v+d
        u=v+2*d
        w=1-min(mid,v)%2
        if x&F.dual[mid]:
            return (F.dual[mid].bit_length()-1,)+word(F.mate[mid],t+w-1,k-1,x^F.dual[mid])
        return word(u,t+2*w-1,k,x)
    for u,t1,k,x in oracle(n,chords):
        if not k:continue
        for d in (1,-1):
            v=u-2*d
            if v<0 or v>2*n:continue
            mid=u-d
            if not F.dual[mid]&x:continue
            w=1-min(mid,v)%2
            t=t1+1-2*w
            if not k<=t<=n or (d==1)!=(v%2==0 and t>v//2):continue
            j=F.dual[mid].bit_length()-1
            a=word(u,t1,k,x)
            b=(j,)+word(F.mate[mid],t+w-1,k-1,x^F.dual[mid])
            assert set(a)==set(b)
            yield (v,t,k,x),a,b

def mode(a,b):
    if a==b:return 'equal'
    if a[0:] in (a,):
        if b[1:]==tuple(c for c in a if c!=b[0]):return 'move'
        t=a.index(b[0])
        if b==a[t:]+a[:t]:return 'cyc'
        if b[-1:]+b[-2::-1]==a:return 'rev'
        return 'reorder'

if __name__=='__main__':
    from tour_winding import perms
    for n in (4,6,8):
        m=Counter()
        for j,p in enumerate(perms(n+1)):
            chords=tuple((2*i-1,2*((p[i]-1)%(n+1))) for i in range(1,n+1))
            for st,a,b in app(n,chords):
                c=mode(a,b)
                if not m[c]:print(n,c,p,st,a,b)
                m[c]+=1
            if j==300:break
        print(n,m)
