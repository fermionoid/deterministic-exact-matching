"""Permutation oracle and exact coefficient checks for minimum edit tests."""
from itertools import permutations,product
from random import Random
from collections import Counter

from minrepair import minimum_edit, _echelon
from order_trap import packet,packet_witness,_det
from response import codes,interpolate


def oracle(mat,allowed,p):
    """Enumerate the signed polynomial in formal perturbations at all allowed positions."""
    n=len(mat)
    terms=Counter()
    for perm in permutations(range(n)):
        sign=(-1)**sum(y>x for j,x in enumerate(perm) for y in perm[:j])
        part={():sign}
        for i,j in enumerate(perm):
            new={}
            for key,w in part.items():
                if mat[i][j]%p:
                    new[key]=mat[i][j]*w%p
                if (i,j) in allowed:
                    new[key+((i,j),)]=w
            part=new
        terms.update(part)
    return min((len(k) for k,v in terms.items() if v%p),default=None)


def trial(mat,allowed,p,counts):
    out=minimum_edit(mat,allowed,p)
    want=oracle(mat,allowed,p)
    assert (None if out is None else len(out))==want,(mat,sorted(allowed),out,want)
    counts['trials']+=1
    if out is None:
        counts['impossible']+=1
        return
    counts['edits_'+str(len(out))]+=1
    assert all(e in allowed for e in out)
    m=[row.copy() for row in mat]
    for i,j in out:m[i][j]=(m[i][j]+1)%p
    assert _det(m,p)!=0


def grid(n):
    counts=Counter()
    # Four possibilities at each position: constant 0 or 1, editable 0 or 1.
    states=range(4) if n<3 else range(3)
    for v in product(states,repeat=n*n):
        a=[[v[n*i+j]%2 for j in range(n)] for i in range(n)]
        allowed={(i,j) for i,j in product(range(n),repeat=2) if v[n*i+j]>=2}
        trial(a,allowed,5,counts)
    return dict(counts)


def random_tests(seed,count):
    rng=Random(seed)
    counts=Counter()
    for k in range(count):
        n=2+k%5
        p=[2,3,5,1009][k%4]
        mat=[[rng.randint(-1,1) if rng.random()<.5 else 0 for _ in range(n)] for _ in range(n)]
        allowed={(i,j) for i,j in product(range(n),repeat=2) if rng.random()<.5}
        trial(mat,allowed,p,counts)
    return dict(counts)


def gap():
    # A five-square matrix with corank one requiring two edits.
    mat=[[0,0,1,1,1],[0,0,1,1,1],[1,1,2,1,1],[1,1,1,2,1],[1,1,1,1,2]]
    allowed={(i,j) for i,j in product(range(5),repeat=2) if mat[i][j]}
    p=1009
    assert len(_echelon(mat,p,range(5))[0])==4
    out=minimum_edit(mat,allowed,p)
    assert len(out)==oracle(mat,allowed,p)==2
    assert all(any(pm[i]==j and all((k,v) in allowed for k,v in enumerate(pm))
                   for pm in permutations(range(5))) for i,j in allowed)
    return dict(corank=1,minimum=2,edits=out)


def trap_repair(degree):
    n,es,special,rows,free=packet()
    p=1000003
    w=[(1+pow(2,e,p))%p for e in codes(es,degree)]
    mat=[[0]*n for _ in range(n)]
    ids={}
    for e,(u,v,c) in enumerate(es):
        mat[u][v-n]=w[e]
        ids[u,v-n]=e
    cols=sorted(c-1-n for c in special)
    deficiency=len(cols)-len(_echelon(mat,p,cols)[0])
    updates=minimum_edit(mat,ids,p)
    assert updates is not None
    change=[ids[pos] for pos in updates]
    for u,v in updates:
        mat[u][v]=(mat[u][v]+1)%p
    values=[]
    for y in range(10):
        copy=[row.copy() for row in mat]
        for u,v,c in es:
            if c:
                copy[u][v-n]=copy[u][v-n]*y%p
        values.append(_det(copy,p))
    coeffs=interpolate(values,p)
    assert any(coeffs) and len(updates)>=deficiency
    return dict(degree=degree,deficiency=deficiency,edits=change,
                recovered=[i for i,x in enumerate(coeffs) if x],coefficients=coeffs)


def missed():
    # The entry (0,0) is red. All other positions are blue.
    p=1009
    m=[[1,1,0],[1,1,1],[0,1,1]]
    allowed={(i,j) for i,j in product(range(3),repeat=2) if m[i][j]}
    assert minimum_edit(m,allowed,p)==[]
    count=sum(pi[0]==0 and all((i,j) in allowed for i,j in enumerate(pi))
              for pi in permutations(range(3)))
    values=[_det([[v,1,0],[1,1,1],[0,1,1]],p) for v in range(4)]
    assert count==2 and interpolate(values,p)==[p-1,0,0,0]
    return dict(det=-1,matching_count=count)


def run(kind,x=0,y=0):
    if kind=='grid':return grid(x)
    if kind=='random':return random_tests(x,y)
    if kind=='gap':return gap()
    if kind=='missed':return missed()
    if kind=='repair':return trap_repair(x)
    raise ValueError(kind)


if __name__=='__main__':
    import json,sys
    print(json.dumps(run(sys.argv[1],*map(int,sys.argv[2:]))))
