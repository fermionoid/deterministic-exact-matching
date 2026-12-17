"""Hand-checkable examples, including lifting a full-support kernel back to the two rings."""
from ultra_check_40_tools import *
def abstract():
    E=[(0,i) for i in (1,2,3)]+[(i,i+3) for i in (1,2,3)]
    E+=[(7,8),(8,9),(9,10)]+list(product((0,4,5,6),(7,8,9,10)))
    L=lap(11,E)
    assert list(kernel(L))==[127,1920] and rank([r>>7 for r in L[:7]])==1
    assert other(L) is None
    print('abstract example',L,kernel(L))
    P=lap(4,[(0,1),(1,2),(2,3)])
    for d in range(16):
        sol=[x for x in range(16) if (offsets(P,x)^(d&x))==15]
        s=0
        for x in sol:s|=x
        if s==15:
            print('path',d,sol)
            assert all(x.bit_count()%2==0 for x in sol)
def build(sigma):
    M=[6+i for i in sigma]+[sigma.index(i) for i in range(6)]
    def circle(u,rot):
        first=u//6*6
        return first+(u-first+(-1 if (u%2)^(rot>>(u//6)&1) else 1))%6
    for rot in range(4):
        p=0
        for i in range(1,7):
            p=M[circle(p,rot)]
            if not p and i<6:return
    W=[];p=0
    for _ in range(6):
        z=circle(p,3)
        W.extend((p,z));p=M[z]
    T=[v//2 for v in W]
    F=[(T.index(i),11-T[::-1].index(i)) for i in range(6)]
    E=[(i,j) for i,(a,b) in enumerate(F) for j,(c,d) in enumerate(F) if a<c<b<d]
    L=lap(6,E)
    assert rank([r>>3 for r in L[:3]])==2
    assert kernel(L)==[7,56]
    assert all(sum((i in S and j in S) for i,j in E)==2 for S in (range(3),range(3,6)))
    d=other(L);assert d
    K=kernel(L,d)
    labels=[sum(((v>>i)&1)<<j for j,v in enumerate(K)) for i in range(6)]
    assert all(labels)
    m={};z={};val=0
    for i,v in enumerate(W):
        before,after=(z,m) if i%2 else (m,z)
        before[v]=val
        val^=labels[T[i]]
        after[v]=val
    assert val==0
    for v in range(12):
        assert m[v]!=z[v] and z[v]==z[circle(v,3)] and m[v]==m[M[v]]
        assert m[v]==(z if d>>(v//2)&1 else m)[v^1]
        assert z[v]==(m if d>>(v//2)&1 else z)[v^1]
    groups={c:[(v,M[v]) for v in range(6) if m[v]==c] for c in set(m.values())}
    for P in groups.values():
        for j in range(2):
            Y=sorted(e[j] for e in P)
            assert all((a-b)%2 for a,b in zip(Y,Y[1:]+Y[:1]))
    assert len(groups)>=2
    print('real',sigma,'W',W,'word',T,'L',L,'d',d,'basis',K,'groups',groups)
    return True
if __name__=='__main__':
    abstract()
    assert any(build(s) for s in permutations(range(6)))
