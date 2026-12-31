"""Stress the default ordinary matching call on a nested family."""
import sys
from time import perf_counter
from parity_merge import Merge


def family(r):
    # Each of the two labels is feasible. Only the final vertex uses parallel edges.
    e=[(2*i-1,2*i,0,0) for i in range(1,r+1)]
    e.extend((0,v,(v+1)//2,0) for v in range(1,2*r+1))
    e.extend([(0,2*r+1,r+1,p) for p in (0,1)])
    return Merge(2*r+2,e)


if __name__=='__main__':
    if len(sys.argv)>2:sys.setrecursionlimit(int(sys.argv[2]))
    r=int(sys.argv[1])
    g=family(r)
    t=perf_counter()
    print('r',r,'recursion limit',sys.getrecursionlimit(),'vertices',g.n,'edges',len(g.E),flush=True)
    try:
        found=g.minimum(0)
        assert found==(1<<r)-1+(1<<(3*r))
        print('found X',round(perf_counter()-t,3))
    except RecursionError as ex:
        print(type(ex).__name__,str(ex),'elapsed',round(perf_counter()-t,3))
        raise SystemExit(2)
