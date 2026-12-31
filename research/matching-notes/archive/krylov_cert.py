"""An exact finite witness for the common-statistics relaxation. Standard library."""
from functools import lru_cache
from krylov_frame import packings

def witness(n, arcs, v, k, allowed):
    """List extra arcs used in each round. Defaults fill all other departures."""
    extra={a:(b,i) for i,(a,b) in enumerate(arcs)}
    assert len(extra)==len(arcs)
    @lru_cache(None)
    def go(t, pos, choices):
        if t!=k:
            if pos>>v&1:return None
            pos|=1<<v
        if t==n:
            return () if pos==(1<<n)-1 and not choices else None
        if choices.bit_count()>pos.bit_count()*(n-t) + (n-t)*(n-t-1)//2:return None
        def match(p,cols,S,used):
            if not p:
                nxt=go(t+1,cols,S)
                return None if nxt is None else (used,)+nxt
            a=(p&-p).bit_length()-1
            if a in extra:
                b,i=extra[a]
                if S>>i&1 and not(cols>>b&1):
                    r=match(p^1<<a,cols|1<<b,S^1<<i,used|1<<i)
                    if r is not None:return r
            b=(a+1)%n
            if not(cols>>b&1):return match(p^1<<a,cols|1<<b,S,used)
            return None
        return match(pos,0,choices,0)
    a=go(0,0,allowed)
    go.cache_clear()
    return a

def verify(n,A,v,k,ls):
    pos=set()
    count=[0]*len(A)
    assert len(ls)==n
    for t,mask in enumerate(ls):
        if t!=k:
            assert v not in pos
            pos.add(v)
        steer={}
        for i,(a,b) in enumerate(A):
            if mask>>i&1:
                assert a in pos and a not in steer
                steer[a]=b;count[i]+=1
        dest={steer.get(a,(a+1)%n) for a in pos}
        assert len(dest)==len(pos)
        pos=dest
    if k!=n:
        assert v not in pos
        pos.add(v)
    assert len(pos)==n
    return count

def test(n,A,k,show=True):
    W=[[(i+1)%n]+[y for x,y in A if x==i] for i in range(n)]
    P=packings(W)
    assert k not in P
    if show:print('packing sizes',sorted(P))
    m=len(A);full=(1<<m)-1
    for j,E in enumerate((A,[((-y)%n,(-x)%n) for x,y in A])):
        for v in range(n):
            for bits in range(1<<(m-1)):
                left=witness(n,E,v,k,bits)
                if left is None:continue
                right=witness(n,E,v,k,full^bits)
                if right is None:continue
                a,b=[verify(n,E,v,k,u) for u in (left,right)]
                assert all(x+y==1 for x,y in zip(a,b))
                if show:print(j,v,*(''.join(format(x,'0%dx'%((m+3)//4)) for x in u) for u in (left,right)))
                break
            else:return False
    return True
if __name__=='__main__':
    A=[(0,7),(1,8),(2,0),(4,1),(5,2),(6,3),(7,5),(9,6)]
    assert test(10,A,5)
