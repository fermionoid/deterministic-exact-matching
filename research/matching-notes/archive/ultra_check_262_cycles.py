"""Independent binary-cost examples. Physical left vertices 0,...,m. Right m+1,...,2m."""
from ultra_check_261_spectrum import actual
from collections import Counter

def family(p,q):
    L=2*p+1
    m=4*p+1+q*L
    t=2*p
    E=[(i,m+i,int(i<=t)) for i in range(1,m+1)]
    E.extend((i-1,m+i,int(i>t)) for i in range(1,m+1))
    cycles=[]
    for j in range(p):
        cycles.append((2*j+1,2*j+2))
    for j in range(q):
        cycles.append((4*p+2+j*L,4*p+1+(j+1)*L))
    E.extend((b,m+a,int(a>t)) for a,b in cycles)
    X=set(E[:m])
    vertex_set=set()
    gains=[]
    for a,b in cycles:
        selected={e for e in E if a<=e[0]<=b and m+a<=e[1]<=m+b}
        old=selected&X
        new=selected-X
        assert len(new)==len(old)==b-a+1
        def ends(F):
            return Counter(v for i,j,c in F for v in (i,j))
        assert ends(old)==ends(new)
        assert not (vertex_set & set(ends(new)))
        vertex_set.update(ends(old))
        gains.append(sum(e[2] for e in new)-sum(e[2] for e in old))
    assert gains==[-2]*p+[L]*q
    assert not vertex_set & {0,4*p}
    expected=[]
    for i in range(m+1):
        neg=sum(i<a for a,b in cycles[:p])
        pos=sum(i<a for a,b in cycles[p:])
        g=-i if i<=2*p else i-4*p
        expected.append({t+g-2*u+L*v for u in range(neg+1) for v in range(pos+1)})
    expected.extend(set() for _ in range(m))
    return m,E,t,expected

if __name__=='__main__':
    for p in range(1,7):
        for q in range(1,7):
            m,E,t,expected=family(p,q)
            spectra,deg=actual(m,E)
            assert deg<=3 and spectra==expected
            B=[i for i,S in enumerate(spectra) if t in S]
            assert B==[0,4*p]
            f=[min(sum(a<t for a in spectra[i]),sum(a>t for a in spectra[i])) for i in B]
            assert f==[p,0]
            if p==q:print(p,q,2*m+1,t,B,f)
    print("36 checks passed")
