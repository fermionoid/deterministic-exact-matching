"""Reproduce the large conditional support without iterating it."""
import odd_joins as o

def rank(rows):
    piv={}
    for v in rows:
        while v:
            k=v & -v
            if k not in piv:
                piv[k]=v
                break
            v^=piv[k]
    return len(piv)

def check(extra):
    h=31
    E=[]
    n=3*h+2*int(bool(extra))
    for i in range(h):
        E.extend([(i,i+h),(i+h,i+2*h),(i+2*h,i)])
    E.extend((i,(i+1)%(3*h)) for i in range(3*h))
    E.extend([(3*h,3*h+1)]*extra)
    # Explicit T=empty solution for target 1 mod 9.
    witness=[0,1]+list(range(3*h,5*h))
    assert len(witness)%9==1
    assert all(sum(E[j].count(v) for j in witness)%2==0 for v in range(n))
    m=len(E)
    weights=(1,)*m
    off,B=o.graph_space(n,E,0)
    cost,t=o.combine(off,B,weights,1,9)
    assert cost==weights and t==1
    J=(1<<m)-1
    d=rank(B)
    C=o.packing(n,E,B,J,d,9)
    assert C[:-1]==[7<<(3*i) for i in range(h)]
    M=C[-1]
    assert M==((1<<(3*h))-1)<<(3*h)
    j=next(i for i,b in enumerate(B) if b&M)
    assert j==31 and rank([b&M for b in B])==63 and rank([b&M for b in B[j+1:]])==62
    print('vertices/edges/d/limit',n,m,d,2*(2*d+1).bit_length()+4,flush=True)
    # Stop on the first huge call at the input to words. Verify how many bits
    # the unmodified unit_probability passed to its generator.
    class LimitReached(Exception):pass
    old=o.words
    def bounded(z,basis):
        if len(basis)>20:
            assert len(basis)==62 and rank(basis)==62
            assert all(not b&~M for b in basis)
            print('first blocked count',1<<len(basis),flush=True)
            raise LimitReached
        return old(z,basis)
    try:
        o.words=bounded
        o.good_base(C,off,B,J,cost,3)
    except LimitReached:
        pass
    else:
        raise AssertionError('expected a large projection')
    finally:
        o.words=old

if __name__=='__main__':
    check(0)
    check(1699)
