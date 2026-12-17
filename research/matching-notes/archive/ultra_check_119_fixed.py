"""Narrow integer behavior of the two public routes and the Hungarian helper."""
import warnings
import numpy as np
import odd_permutation as op
import first_gap as fg

I=np.int8
g=[[-100,100],[0,0]]
with warnings.catch_warnings(record=True) as captured:
    warnings.simplefilter("always")
    val,row,L,R=fg.hungarian(np.array(g,dtype=I))
print('numpy',np.__version__,'helper',int(val),row,'warnings',len(captured))
print('Python grid',fg.hungarian(g))
print('actual cost',sum(g[i][j] for j,i in enumerate(row)))
with warnings.catch_warnings():
    warnings.simplefilter('error')
    G=op.reduce_graph(I(2),np.array([(0,0,1),(0,1,0),(1,1,0),(1,0,0)],dtype=I),I(0))
    for i in [1,3]:
        assert G.project(G.lift([I(i)]))==(i,)
    x,y=op.close_forests(I(5),iter([(I(1),I(3))]),iter([(I(1),I(2))]),I(2))
    assert (x,y)==op.close_forests(5,[(1,3)],[(1,2)],2)
    E=[(0,1,0),(1,0,1),(2,3,0),(3,2,1),(1,3,0)]
    assert fg.first_gap(I(4),np.array(E,dtype=I),I(1))[:3]==(0,1,2)
print('public routes OK')

