"""Adversarial certificates for the large-projection argument, no solver imports."""
from itertools import combinations
from collections import Counter

def L(d):
    return 2*(2*d+1).bit_length()+4

def space(E):
    piv={}
    basis=[]
    for i,(a,b) in enumerate(E):
        y=(1<<a)^(1<<b)
        x=1<<i
        while y:
            h=y&-y
            if h not in piv:
                piv[h]=(x,y)
                break
            u,v=piv[h]
            x^=u
            y^=v
        if not y:
            basis.append(x)
    return basis

def boundary(E,x):
    y=0
    for i,(a,b) in enumerate(E):
        if x>>i&1:y^=(1<<a)^(1<<b)
    return y

def span(B):
    S=[0]
    for b in B:
        S+=[x^b for x in S]
    return S

def check_square():
    E=[(t+i,t+j) for t in (0,6) for i in (0,1,2) for j in (3,4,5)]
    E.extend([(0,6),(6,1),(1,7),(7,0)])
    # Min cut and minimum cycle length by direct enumeration.
    assert min(sum((s>>a^s>>b)&1 for a,b in E) for s in range(1,(1<<12)-1))==3
    U=space(E)
    even=span(U)
    assert len(U)==11 and min(x.bit_count() for x in even if x)==4
    C=15<<18
    A=sum(1<<i for i in (18,19,3,0))  # 0-6-1-3-0
    B=sum(1<<i for i in (18,9,12,21)) # 0-6-9-7-0
    assert A in even and B in even and C in even and A&B==1<<18
    offset=(1<<19)|(1<<20)
    T=boundary(E,offset)
    delta=lambda x:4-2*(x&C).bit_count()
    unit=lambda x:int(delta(x)%3!=0)
    assert not unit(offset)
    for z in even:
        x=z^offset
        assert delta(x)-delta(x^A)-delta(x^B)+delta(x^A^B)==4*(1-2*((x>>18)&1))
        assert boundary(E,x)==T
    good=sum(unit(offset^x) for x in even)
    assert good*4==len(even)
    # One block's conditional expectation, comparing both choices exactly.
    base=offset
    for i,u in enumerate(U):
        rest=span(U[i+1:])
        a,b=[sum(unit(y^z) for z in rest) for y in [base,base^u]]
        if a<b:base^=u
    assert unit(base) and boundary(E,base)==T
    q=9
    blocks=163
    d=blocks*len(U)
    assert d>=8*(q-1)*L(d)
    # 32 disjoint copies are enough. For the other blocks use offset.
    Q=4*(q-1)
    base_score=Q*base.bit_count()+(blocks-Q)*offset.bit_count()
    answers={(base_score+s*delta(base))%q for s in range(q)}
    assert len(answers)==q
    r1=len(space(E[:18]))
    assert len(U)-r1==3
    print('unit square',good,len(even),'d,L',d,L(d),'remaining rank',d-Q*(len(U)-r1),'residues',sorted(answers))

def check_edges():
    # Core plus vertices isolated after deleting bridges in H.
    core=[(a,b) for j in range(600) for a,b in combinations([0,3*j+1,3*j+2,3*j+3],2)]
    F=[(0,i) for i in range(1801,3601)]
    H=core+F
    d=len(space(H))
    assert d==1800 and d>=8*8*L(d) and 3601>2*d
    assert len(space(core))==d
    print('isolates',3601,2*d,'after removal',1801)
    # One long pure cycle per component. D\J is a triple at each link.
    a=2048
    H=[(i,i+1) for i in range(a)]+[(a,0)]
    assert len(space(H))==1 and len(space([]))==0
    d=1792
    assert d==8*8*L(d) and len(H)>24*L(d)
    gain=(3*a+1)%9
    assert len({i*gain%9 for i in range(9)})==9
    print('expanded cycle',len(H),'label count',1,'rank loss',1)
    # All lifted cycles may share a zero-cost edge but no nonzero-cost edge.
    assert len({(i+(i%2)*0)%9 for i in range(9)})==9
    # Contrast with projecting only to J, so the shared edge costs 3.
    reachable={(i+(i%2)*3)%9 for i in range(9)}
    assert reachable=={0,1,2,4,6,8} and len({i*4%9 for i in range(9)})==9
    print('shared nonunit',sorted(reachable))

if __name__=='__main__':
    check_square()
    check_edges()
