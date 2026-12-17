"""A growing exact target with unrestricted blue 3-by-3 choices.

The physical determinant is compared against a separate expansion in the
unpermuted cells. Only the second evaluation has access to the layout.
"""
from itertools import permutations,product
from math import prod
from test_hidden import Board,P
from hidden import probe,values

PI=2**127-1


def triangles(a):
    groups=2*a+1
    h=3*groups
    g=Board(h)
    for i,j,k in product(range(groups),range(3),range(3)):
        marked=1<=i<=a and j==k==2
        g.add(3*i+j,h+3*i+k,int(marked),a)
    arcs=[(0,i) for i in range(1,a+1)]
    arcs.extend((i,j) for i in range(1,a+1) for j in range(a+1,2*a+1))
    arcs.extend((j,0) for j in range(a+1,2*a+1))
    for i,j in arcs:
        g.add(3*i,h+3*j,0,1)
    return g,arcs


def direct(weights,g,arcs,a,r,p):
    pair=[]
    for start,q in g.paths:
        off,on=1,-1
        for j in range(q):
            i=start+10*j
            d,e,f,x,y,w,u,v,z=weights[i:i+9]
            off=off*(d*e*f+x*y*w)%p
            on=on*u*e*(v*f-z*w)%p
            if j<q-1:off=off*weights[i+9]%p
        pair.append((off,on))
    groups=2*a+1
    local=[]
    for i in range(groups):
        both=[]
        for external in (0,1):
            poly=[0,0]
            rows=range(external,3)
            for perm in permutations(rows):
                marked=int(1<=i<=a and perm[-1]==2)
                s=(-1)**sum(u>v for j,v in enumerate(perm) for u in perm[:j])
                used={3*j+k for j,k in zip(rows,perm)}
                prodterm=prod(pair[9*i+l][int(l in used)] for l in range(9))
                poly[marked]=(poly[marked]+s*prodterm)%p
            both.append(poly)
        local.append(both)
    arc_data=dict(zip(arcs,pair[9*groups:],strict=True))
    def term(cycle):
        used=set(i for i,j in cycle)
        out=[1]+[0]*r
        for e,(b,c) in arc_data.items():
            out[0]=out[0]*(c if e in cycle else b)%p
        for i,both in enumerate(local):
            x,y=both[int(i in used)]
            for j in reversed(range(1,r+1)):
                out[j]=(out[j]*x+out[j-1]*y)%p
            out[0]=out[0]*x%p
        return out[-1]
    answer=term(set())
    for i in range(1,a+1):
        for j in range(a+1,2*a+1):
            answer+=term({(0,i),(i,j),(j,0)})
    return answer%p


def run(x,y,z):
    a,seed,r=x,y,z
    assert a>=4 and 0<=r<=a
    state=4
    for _ in range(125):state=(state*state-2)%PI
    assert not state
    g,arcs=triangles(a)
    n,es,raw,parity=g.shuffle(seed)
    assert n==150*a*a+60*a-12 and len(raw)==189*a*a+90*a-9
    bound=(1+a*a)**2*36**5*(1+36*a)**2+36*(2*a+1)+(36*a)**2
    assert PI>n*bound
    got=probe(n,raw,r,PI,7,P)
    w=values(n,es,PI,7,P,2,1)
    # A joining column precedes the three private columns, while its
    # row follows the three private rows. Each such inversion costs a sign.
    parity*=(-1)**sum(q-1 for start,q in g.paths)
    predicted=parity*direct(w,g,arcs,a,r,P)%P
    assert predicted==got['residue']
    return dict(n=n,m=len(raw),r=r,rank_lower=2*(a+1),**got)


if __name__=='__main__':
    import sys,json
    print(json.dumps(run(*map(int,sys.argv[1:]))))
