"""Retest stack depth, isolated labels, sparse endpoints, arbitrary-size Python ints."""
import sys
from dyadic_joins import solve
from dyadic_witness import high_graph, high_witness, parity_count

def test():
    q=1<<1100
    assert solve(2,[(0,1,1)],3,1,q)==1
    assert solve(2,[(0,1,1)],3,1+(q>>1),q) is None
    assert solve(1<<70,[(0,0,1)],0,1,8)==1
    stats={}
    assert solve(2,[(0,1,1)],3,1,4,stats)==1 and stats['nodes']==1
    assert solve(0,[],0,0,q)==0
    assert solve(0,[],0,q-2,q) is None
    print("old probes passed",stats)
    k=1<<4096
    for z,x in [(1,1),(3,None)]:
        stats={}
        assert solve(1,[(0,0,k)],0,z*k,4*k,stats)==x
        assert stats['nodes']>=4097
        print('halving',z,stats)
    for t in (0,1):
        stats={}
        w=solve(1,[(0,0,1)]*81,0,t,128,stats)
        assert w.bit_count()==t and stats['loop']>=81
        print('same modulus',t,stats)
    # Combine long halving with a branched NO and a digit large enough for a carry.
    stats={}
    assert solve(2,[(0,1,k),(1,0,k),(1,1,-2*k)],0,k,8*k,stats) is None
    assert solve(2,[(0,1,k),(1,0,k),(1,1,-2*k)],0,6*k,8*k,stats)==4
    print('mixed',stats)
    n=1<<500
    h=n-1
    edges=[(h,0,2),(1,h,1)]+[(h,h,1)]*4
    assert solve(n,edges,3,3,4)&3==3
    assert high_graph(n,edges,3,3,4)==31
    assert high_witness(n,edges,3,3,4)==3
    assert parity_count(n,edges,3,3,4)==0
    assert parity_count(n,edges[:5],3,3,4)==1
    assert not parity_count(n,edges,1<<4000,3,4)
    assert solve(n,edges,1<<4000,3,4) is None
    assert solve(n,[(4000,h,2),(h,3900,3)],(1<<4000)|(1<<3900),5,8)==3
    print("sparse passed")
    # Direct parity_count is only polynomial in q as a number on arbitrary instances.
    for f in [solve,high_graph,high_witness,parity_count]:
        try: print('q=2^1100 loop weight -1',f.__name__,f(1,[(0,0,-1)],0,-1,q))
        except OverflowError as exc:
            assert f==parity_count
            print('standalone count limit',type(exc).__name__,exc)

if __name__=='__main__':
    sys.setrecursionlimit(48)
    test()

def compare_entry_points():
    import dyadic_joins as j
    for q in [4,8,16,32]:
        E=[(i,i,1) for i in range(q-1)]
        r=q-2
        odd=(1<<(q-1))-1
        x,basis=j.condition(*j.graph_space(q-1,[(u,v) for u,v,_ in E],0),odd,1)
        frame=j.symplectic_frame(basis,odd,r)
        assert x==1 and len(frame)==r
        for h in range(r//2):
            assert frame[2*h]^frame[2*h+1]==(1<<(r-h))^(1<<(h+1))
        ordinal=2*((1<<r)-1)//3
        assert ordinal^(ordinal>>1)==(1<<r)-1
        if q<=16:
            seen=0
            generator=j.words
            def measured(a,B):
                nonlocal seen
                for z in generator(a,B):
                    seen+=1
                    yield z
            try:
                j.words=measured
                assert j.solve(q-1,E,0,q-1,q)==odd
                assert seen==ordinal+1
            finally:
                j.words=generator
        assert high_witness(q-1,E,0,q-1,q)==odd
        print('modulus',q,'old trials',ordinal+1,'measured' if q<=16 else 'derived only','new witness OK')

if __name__=='__main__':
    compare_entry_points()
