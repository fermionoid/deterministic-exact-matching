"""A new stress family for the active-prefix modification."""
import odd_joins as o
from fractions import Fraction

def example(q):
    h=q-2
    E=[]
    for b in range(4):
        z=6*h*b
        for i in range(h):
            u,v=z+i,z+h+i
            a,c=z+2*h+i,z+3*h+i
            E.extend([(u,a,1),(a,v,1),(v,c,-1),(c,u,-1)])
    for b in range(4):
        z=b*6*h
        E.extend((z+i,z+(i+1)%(2*h),1) for i in range(2*h))
    for b in range(4):
        z=b*6*h
        for i in range(h):
            a,c=z+2*h+i,z+3*h+i
            x,y=z+4*h+i,z+5*h+i
            E.extend([(a,x,0),(x,y,0),(y,c,0)])
    return 24*h,E

def test(q):
    h=q-2
    n,E=example(q)
    O=[(a,b) for a,b,_ in E]
    z,B=o.graph_space(n,O,0)
    W,t=o.combine(z,B,tuple(w for _,_,w in E),2,q)
    assert z==0 and t==2
    J=(1<<(24*h))-1
    assert sum(1<<i for i,w in enumerate(W) if w)==J and len(B)==12*h+4
    expect=[15<<(4*j) for j in range(4*h)]+[((1<<(2*h))-1)<<(16*h+2*h*b) for b in range(4)]
    assert o.packing(n,O,B,J,len(B),q)==expect
    assert all(o.unit_probability(c,z,B,W,q)==Fraction(1,4) for c in expect[:-4])
    assert len(o.split_basis(B,expect[-4])[0])==h+1
    print('q / n / m / d / prefix expectation / next rank',q,n,len(E),len(B),h,h+1,flush=True)
    stats={}
    ans=o.solve(n,E,0,2,q,q,stats)
    assert ans is not None and stats['pack']==1
    print('full solve passed',q,stats,flush=True)

if __name__=='__main__':
    test(7)
    test(11)

def verify_large(q=67):
    h=q-2
    n,E=example(q)
    old=o.words
    class LargeProjection(Exception):
        pass
    seen=[]
    def recording(off,B):
        if len(B)>20:
            assert len(B)==h+1
            expected_mask=((1<<(2*h))-1)<<(16*h)
            assert all(not (b&~expected_mask) for b in B)
            assert len(seen)==4*h and all(x==3 for x in seen)
            print('stopped before',1<<len(B),'assignments; preceding ranks',len(seen),seen[0],flush=True)
            raise LargeProjection
        seen.append(len(B))
        return old(off,B)
    try:
        o.words=recording
        o.solve(n,E,0,2,q,q)
    except LargeProjection:
        return
    finally:
        o.words=old
    raise AssertionError('expected large projection')

if __name__=='__main__':
    verify_large()
