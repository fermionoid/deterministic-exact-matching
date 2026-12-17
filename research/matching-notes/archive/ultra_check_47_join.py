"""Two Petersen blocks with overlapping coordinate supports."""
from ultra_check_47_common import *

def check(center):
    N=[1,4,5]
    L=[(x,y) for x,y in pet() if x and y]
    E=L+[(x+9,y+9) for x,y in L]+[(x,y+9) for x in N for y in N
                if (x==5 or y==5) and (center or x!=5 or y!=5)]
    P=pms(18,[(x-1,y-1) for x,y in E])
    D=mask(range(24,len(E)))
    W=[p for p in P if (p&D).bit_count()==1]
    # In each local Petersen the only excluded simple PM is the five spokes.
    C1=cut(E,mask(range(5,10)));C2=cut(E,mask(range(14,19)))
    C=cut(E,mask(list(range(5,10))+list(range(10,14))))
    def z(p,C):return (p&C).bit_count()//2
    def state(p):return z(p,C1),z(p,C2)
    R=Counter(state(p) for p in W)
    assert set(R)=={(0,0),(0,2),(2,0)}|({(2,2)} if center else set())
    assert all(z(p,C)==sum(state(p)) for p in W)
    A=[p for p in W if state(p)==(0,0)]
    assert all(any(p>>j&1 for p in A) for j in range(len(E)))
    HL=[p for p in W if not z(p,C2)];HR=[p for p in W if not z(p,C1)]
    def dim(Y):
        # Exact rational rank from nonzero pivots with integral row operations.
        piv={}
        for p in Y:
            v=row(p,len(E))
            for j in range(len(E)):
                if not v[j]:continue
                if j not in piv:piv[j]=v;break
                a=piv[j]
                v=[x*a[j]-y*v[j] for x,y in zip(v,a)]
        return len(piv)-1
    dims=list(map(dim,(A,HL,HR,W)))
    assert dims[1:]==[dims[0]+1,dims[0]+1,dims[0]+2]
    for U in [HL,HR]:
        assert min(z(p,C) for p in U if p not in A)==2
    print('crossing',E[24:],'counts',dict(R),'dimensions',dims)
if __name__=='__main__':
    check(False)
    check(True)
