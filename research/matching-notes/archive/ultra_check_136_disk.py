from functools import lru_cache
from itertools import product

@lru_cache(None)
def matchings(a,b):
    if b==a:
        return ((),)
    return tuple(((a,j),)+l+r for j in range(a+1,b,2)
                 for l in matchings(a+1,j) for r in matchings(j+1,b))

def realise(m):
    # disk order 0=O,1,...,m, (X), m^-,...,1^-; position 2m+1-i maps to i.
    N=2*m+1
    for tail in range(1,N):
        L=list(range(tail))+list(range(tail+1,N))
        for edges in matchings(0,2*m):
            partner=[-1]*N
            for i,j in edges:
                a,b=L[i],L[j]
                partner[a]=b;partner[b]=a
            z=0;arr=[];empty=[]
            while z!=tail:
                a=partner[z]
                if z and abs(z-a)==1:
                    empty.append(len(arr)-1)
                arr.append(a)
                z=N-a
            if len(arr)==m:
                yield tuple(min(x,N-x) for x in arr),tuple(empty),tuple(arr)

@lru_cache(None)
def options(m):
    if m==0:return ()
    def paths(x):
        if x<=1:
            yield 0
            return
        yield from paths(x-1)
        for y in paths(x-2):yield y|(3<<(x-2))
    return tuple((1<<(m-1))|x for x in paths(m-1))

@lru_cache(None)
def spec(B):
    m=len(B)
    valid=set(options(m))
    ans=set()
    for x in options(m):
        y=sum(1<<(v-1) for j,v in enumerate(B) if x>>j&1)
        if y in valid:ans.add(x.bit_count())
    return tuple(sorted(ans))

def delete(B,i):
    a=min(B[i:i+2])
    assert abs(B[i]-B[i+1])==1
    return tuple(x-2*(x>a) for x in B[:i]+B[i+2:])

def trace(mmax):
    valid={}
    hit=set()
    for m in range(1,mmax+1):
        total=0
        pairs=set()
        fails=[0]*3
        for B,empty,arr in realise(m):
            total+=1
            pairs.add(B)
            S=spec(B)
            if not S or S[0]+2>m:continue
            g=S[0]
            adj=[i for i in range(m-1) if abs(B[i]-B[i+1])==1]
            def ok(i):
                v=delete(B,i)
                return v in valid[m-2] and spec(v) and spec(v)[0]<=g
            assert all(delete(B,i) in valid[m-2] for i in adj)
            if any(ok(i) for i in empty):
                assert len(S)==(m-g)//2+1
                continue
            for t,bad in enumerate((len(S)<(m-g)//2+1,
                                    not any(ok(i) for i in adj),True)):
                if bad:
                    fails[t]+=1
                    if t not in hit:
                        print("FAIL",t,m,B,S,"empty",empty,"arr",arr,"all",
                              [(i,delete(B,i) in valid[m-2],spec(delete(B,i))) for i in adj],flush=True)
                        hit.add(t)
        valid[m]=pairs
        print(m,total,len(pairs),fails,flush=True)
if __name__=='__main__':
    import sys
    trace(int(sys.argv[1]))

