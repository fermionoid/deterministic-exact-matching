"""Independent exact verification. No imports from other task scripts."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product

blue={(1,2),(4,5),(6,7),(8,9),(10,11),(12,13),
      (0,7),(0,3),(2,3),(2,5),(0,11),(0,13)}
red={(0,1),(3,4),(5,6),(7,8),(9,10),(11,12),
     (2,7),(0,13),(2,13)}
colors=(blue,red)
I=((1,0),(0,1))
A=((1,0),(0,-1))
B=((0,1),(1,0))
V=range(14)
drop={(v,v) for v in V}|{(6,0),(10,0)}|{(12,j) for j in V if j%2}|{(13,j) for j in V if j!=1}


def count(free):
    if not free: return Counter({0:1})
    i=min(free)
    result=Counter()
    for c,E in enumerate(colors):
        for j in free-{i}:
            if (i,j) in E:
                for t,z in count(free-{i,j}).items():result[t+c]+=z
    return result


def build(a=A,b=B):
    weights={(0,1):a,(2,7):b}
    def W(i,j,c,r,s):
        if i==j: return 0
        pair=(min(i,j),max(i,j))
        if pair not in colors[c]:return 0
        return (1 if i<j else -1)*weights.get(pair,I)[r][s]
    rows=[(i,j,c,r) for i,j in combinations(V,2) for c in (0,1) if (i,j)not in colors[c] for r in (0,1)]
    cols=[(p,q,s) for p,q in product(V,repeat=2) if (p,q)not in drop for s in (0,1)]
    assert len(rows)==len(cols)==322
    return [[(W(p,j,c,r,s) if q==i else W(i,p,c,r,s) if q==j else 0)
             for p,q,s in cols] for i,j,c,r in rows]


def determinant(M):
    """Exact rational elimination on the fixed square submatrix."""
    n=len(M)
    t=[{j:Fraction(x) for j,x in enumerate(row) if x} for row in M]
    det=Fraction(1)
    for j in range(n):
        a=next((k for k in range(j,n) if j in t[k]),None)
        if a is None:return 0
        if a!=j:
            t[a],t[j]=t[j],t[a]
            det=-det
        d=t[j].pop(j)
        det*=d
        for i in range(j+1,n):
            if j in t[i]:
                ratio=t[i].pop(j)/d
                for k,v in t[j].items():
                    z=t[i].get(k,0)-v*ratio
                    if z:t[i][k]=z
                    else:t[i].pop(k,None)
    assert det.denominator==1
    return int(det)

if __name__=='__main__':
    hist=count(set(V))
    print('PM by red count',sorted(hist.items()))
    assert not hist[3]
    for a,b in [(A,B),(I,I),(((2,1),(1,1)),((1,1),(1,2))),(((1,1),(0,1)),((1,0),(1,1)))]:
        t=determinant(build(a,b))
        print('blocks',a,b,'minor',t,'mod 5',t%5)

