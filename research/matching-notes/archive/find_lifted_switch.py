"""Search for a constant-sized pair of cycles supporting fast and slow steps."""
from z3 import *
from itertools import count
from time import time

def one(phases, p, group, fixed, timeout=12000):
    E,O=group
    Q=4*p
    s=Solver()
    s.set(timeout=timeout)
    edges = []
    z = {}
    for e in E:
        for o in O:
            dist=(phases[o]-phases[e])%Q
            if (e,o) in fixed:
                assert dist==p
            elif not 0<dist<p or (e<7 and o<7):
                continue
            edges.append((e,o,dist))
            z[e,o] = Bool('p%d_%d'%(e,o)),Bool('m%d_%d'%(e,o))
            s.add(Not(And(z[e,o])))
            if (e,o) in fixed:
                s.add(z[e,o][fixed[e,o]])
    for vertex in E+O:
        allowed=[a for e,o,d in edges if vertex in (e,o) for a in [z[e,o]]]
        if len(allowed)<2:return
        for side in (0,1):
            s.add(PbEq([(a[side],1) for a in allowed],1))
    s.add(PbEq([(z[e,o][a],d*(-1)**a) for e,o,d in edges for a in (0,1)],Q))
    for it in range(350):
        if s.check()!=sat:return
        M=s.model()
        succ={}
        for e,o,d in edges:
            if is_true(M.eval(z[e,o][0])):succ[e]=o
            if is_true(M.eval(z[e,o][1])):succ[o]=e
        visited=set()
        cycles=0
        for v in E+O:
            if v in visited:continue
            cyc=[]
            y=v
            while y not in visited:
                visited.add(y);cyc.append(y);y=succ[y]
            if len(cyc)==len(succ):return cyc
            S=set(cyc)
            s.add(Or([x for e,o,d in edges if (e in S)!=(o in S) for x in z[e,o]]))
            cycles+=1


def trial(p,j,shift,r):
    Q=4*p
    ph=[0,p,2*p,3*p,p,2*p,3*p]+[shift]
    E=[0,2,5,7];O=[1,3,4,6]
    for i in range(j):
        E.append(len(ph));O.append(len(ph)+1)
        u=(Q*i)//j
        ph.extend([u,(u+r)%Q])
    first=one(ph,p,(E,O),{(0,1):0,(0,4):1,(2,3):0,(5,6):0})
    if not first:return False
    second=one(ph,p,(O,E),{(1,2):0,(4,5):1,(3,0):0,(6,0):1})
    if not second:return False
    print('FOUND',p,j,shift,r,flush=True)
    for a in (E,ph,first,second):print(a)
    return True

for j in range(10,31):
    print('trying',j,flush=True)
    for p in (9,17,30):
        for shift in [0,2*p,p//2,3*p//2]:
            for r in [0,1,p//4,p//3]:
                if trial(p,j,shift,r):quit()
