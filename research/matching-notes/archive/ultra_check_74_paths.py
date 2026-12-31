"""In-process source-line audit of binary_fpt.py only, with controlled calls.
Uses independent public checks for extra cases. Does not inspect imported sources.
"""
import sys,dis
from pathlib import Path
from types import FunctionType
from random import Random
import binary_fpt as f
import ultra_check_74_branches as br
from ultra_check_74_masks import direct, affine
from ultra_check_74_oracles import need,known,check_entry,check_min

src=f.__file__
visited=set()
def trace_call(frame,event,arg):
    if event=='call' and frame.f_code.co_filename==src:
        return trace_line
def trace_line(frame,event,arg):
    if event=='line':
        visited.add(frame.f_lineno)
    return trace_line

def probes():
    for flip in (0,1):
        br.tournament([0,15,3],flip)
        br.tournament([0,15,3]*9,flip)
        br.normal(6,12,flip)
    br.equal(2,1,'fallback')
    br.equal(5,1,'hit')
    br.equal(5,0,'none')
    br.reservoir()
    br.mixed_colors()
    # Cumulative parity directions with an alternating extra equation give
    # repeated heavy columns after systematic reduction.
    n=14
    C=br.tr([10,12,9,0]+[(1<<i)-1 for i in range(4,n)])
    T,t=br.forced(n,4)
    T=[v^(32 if (j>=4 and j%2) else 0) for j,v in enumerate(T)]
    need(f.tournament(C,0,T,t) is None and not br.truth(C,0,T,t))
    n=12
    C=br.tr([10,12,9,0]+[((1<<(4*j))-1)|(r<<(4*j)) for j in (1,2) for r in (10,12,9,0)])
    T,t=br.forced(n,4)
    y=f.tournament(C,0,T,t)
    need(br.truth(C,0,T,t)==(y is not None))
    need(f.extend([0,0],1,3,0,0)==3)
    need(f.reduce_to_masks([1<<j for j in range(8)],2,1) is None)
    R=Random(7404)
    for n in range(2,10):
        for j in range(25):
            C=[R.getrandbits(n) for _ in range(n)]
            w=R.getrandbits(n)
            T=[R.getrandbits(3)|1 for _ in range(n)]
            t=R.getrandbits(3)&6
            direct(C,w,T,t,True,True)
    direct([0],0,[0],0,True)
    for m in range(4,11):
        a=[1<<j for j in range(m)]
        V=known(a)
        for k in (1,2,m-1,m-2):
            for y in (0,1,3,7,(1<<k)-1,1<<(m+1)):
                check_entry(a,k,y,V)
    a=[1<<i for i in range(8)]+[3,12,48,192]
    for k in (1,-1,4,6):
        check_min(a,k,255,known(a))
    # Outside the public preconditions, only reported as helper diagnostics.
    need(f.minimum([1,2,3],3,2)==3)
    _,free,s0=f.lin([1,3],2)
    need(f.low_polar([1,1],1,[1,3],2,s0,free) is None)

if __name__=='__main__':
    sys.settrace(trace_call)
    try:
        probes()
    finally:
        sys.settrace(None)
    executable=set()
    def track(code):
        executable.update(i for _,i in dis.findlinestarts(code) if i>code.co_firstlineno)
        for c in code.co_consts:
            if isinstance(c,type(code)):
                track(c)
    for v in vars(f).values():
        if isinstance(v,FunctionType) and v.__code__.co_filename==src:
            track(v.__code__)
    lines=Path(src).read_text().splitlines()
    print('tracked lines',len(executable),'not visited',[(i,lines[i-1]) for i in sorted(executable-visited)])
