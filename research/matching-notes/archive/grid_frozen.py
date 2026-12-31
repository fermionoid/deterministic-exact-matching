"""Seek conflicting forced roots with shared and interleaved external pairs."""
from grid_obstruction_mip import *

def two(n=6,i=1,j=4,typ=0,alt=0):
    E=cycle(n,1+int(alt>0))
    z,w=2*n,2*n+1
    for slot,k in enumerate([i,j]):
        if slot and typ%2:z,w=w,z
        pts=[2*k,2*k+1,2*k-1,2*k+2]
        for s,t in enumerate(pts):
            if slot and typ>>1&(1<<s):
                E.append((t,2*n+2+((alt>>(1+s))&1),0));continue
            E.append((t,z if s<2 else w,0))
        E.append((2*k+2,2*k-2,0))
        E.append((2*k+3,2*k-1,0))
    return E

def three(n=5,i=1,j=3,typ=0):
    E=cycle(n,1)
    z,w=2*n,2*n+1
    for k in [i]:
        E.extend([(z,2*k,0),(z,2*k+1,0),(2*k-1,w,0),(2*k+2,w,0),(2*k+2,2*k-2,0),(2*k+3,2*k-1,0)])
    for s,(a,b) in enumerate([(2*i+1,2*j+1),(2*i,2*((j+1)%n))]):
        if typ>>(2*s)&3:
            q=typ>>(2*s+1)&1
            E+=[(a,z+q,0),(b,w-q,0)]
        else:
            E.append((a,b,0))
    return E

def test1(v,k,arr,n):
    for z,E in enumerate(arr):
        F=list()
        seen=set()
        for a,b,c in E:
            h=min(a,b),max(a,b)
            if h not in seen:
                F.append((a,b,c));seen.add(h)
        A=Model(n,F,v,k,6143)
        r=A.run()
        print(z,len(F),A.cols,r,flush=True)
        if type(r)!=str:break

if __name__=='__main__':
    test1('C',6,[two(typ=j) for j in range(2)],6)
    test1('C',6,[three(typ=j) for j in [0,1,2,4,8,5,6,9,10]],5)
    test1('A',6,[three(typ=j) for j in [0,1,2,4,8,5,6,9,10]],5)
