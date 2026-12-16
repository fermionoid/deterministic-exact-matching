"""The same labelled support can hide opposite answers from local probes."""
from itertools import permutations,product
from random import Random
from collections import Counter
from serial import Serial
from test_response import enumerate_pm
from test_adjacent import sparse_det


def inputs(q):
    pairs=[(0,2),(0,3),(1,2),(1,3)]
    return [Serial(4,[(u,v,c) for (u,v),c in zip(pairs,bits)],1,q,True)
            for bits in [(1,0,0,1),(1,1,0,0),(1,0,0,0)]]


def count_oracle(a):
    """Unsigned count without enumerating 2^q orientations of each wire.
    Check support by lifting actual resolved matchings too.
    """
    terms=[m for m in enumerate_pm(4,a.base.original_es)
           if sum(a.base.original_es[i][2] for i in m)==1]
    # A wire always contributes two completions per stage. The two former
    # parallel routes disappear: count each macro real selection once.
    cnt=0
    for j in (0,1):
        for free in [None]+list(range(4)):
            for alt in range(a.base.variants(j,int(free is not None))):
                for m in terms:
                    # Enumerate dummy completions including the double diagonal.
                    rem=set(range(6)) if free is None else set(range(6))-set(a.base.es[free][:2])
                    rows=sorted(x for x in rem if x<3)
                    cols=sorted(x for x in rem if x>=3)
                    for c in permutations(cols):
                        variants=[]
                        for u,v in zip(rows,c):
                            variants.append([i for i,d in enumerate(a.base.dummy) if d==(u,v)])
                        for chosen in product(*variants):
                            # In copy j every dummy route is unused. Only the
                            # first single path can occupy the two splice sites.
                            n=1
                            if not (j==0 and free is None):
                                n*=3
                                if 0 not in chosen:n*=3
                            cnt+=n
    stages=sum(len(gates) for links,gates in a.wires.values())
    if terms:
        used=set()
        for pm in a.cover(terms[0]):
            assert a.project(pm)==sorted(terms[0])
            used.update(pm)
        assert used==set(range(len(a.edges)))
    return len(terms),cnt,stages


def setup(q):
    gs=inputs(q)
    N=gs[0].order
    support=[(u,v) for u,v,c in gs[0].edges]
    assert len(support)==len(set(support))
    assert all(g.order==N and g.target==gs[0].target for g in gs)
    assert all([(u,v) for u,v,c in g.edges]==support for g in gs)
    diff=[i for i,es in enumerate(zip(*(g.edges for g in gs))) if len(set(es))>1]
    return gs,diff


def graph(q):
    gs,diff=setup(q)
    counts=[count_oracle(g) for g in gs]
    assert [x[0] for x in counts]==[0,2,1]
    return dict(N=gs[0].order,m=len(gs[0].edges),target=gs[0].target,
                colour_positions=len(diff),counts=counts)


def det(g,values,y,p):
    return sparse_det(g.order,g.edges,lambda i:i<g.order//2,y,p,values)


def probes(q,seed):
    gs,diff=setup(q)
    rng=Random(seed)
    g=gs[0]
    p=1000003
    target=g.target
    stages=5*(2*q+1)
    # Edge 1 is blue in the first instance and red in the second one.
    exposed=[gate[1][0][2] for gate in g.wires[0,1][1]]
    cases=[{}, {i:2 for i in exposed[:-1]}]
    for rep in range(5):
        pos=rng.sample(range(len(g.edges)),q-2)+[diff[rep%len(diff)]]
        cases.append({i:rng.randrange(2,500) for i in pos})
    comparisons=0
    for y in (1,p-1,2,17):
        for case in cases:
            vals=[det(a,case,y,p) for a in gs]
            assert len(set(vals))==1
            comparisons+=1
            if not case:
                scale=(g.base.h+1)**2*pow(2,stages,p)
                expect=scale*(pow(y,target-1,p)+pow(y,target+1,p))%p
                assert vals[0] in (expect,(-expect)%p)
    # At the threshold the full polynomials differ, even though the target
    # itself is still hidden. One ordinary evaluation witnesses the difference.
    first=[det(a,{i:2 for i in exposed},2,p) for a in gs]
    assert first[0]!=first[1] and first[0]==first[2]
    witness=[0,3]
    edits=gs[2].edits(witness)
    assert len(set(edits))==3*q
    for v in (gs[1],gs[2]):
        occupied=v.witness(witness)
        assert v.project(occupied)==witness
    return dict(q=q,probe_groups=comparisons,matrices=3*comparisons,at_q=first,
                edit_support=len(edits))


def balance(h):
    # Additional high radix for the absent edge flag in the uniform version.
    B=6*h
    states=[]
    for flag in [0,1]:
        for k in range(flag,h+flag):
            for miss in range(k-flag+1):
                for red in range(k-flag-miss+1):
                    states.append((k,miss,red,flag))
    C=Counter()
    for (k,a,x,c),(l,b,y,d) in product(states,repeat=2):
        value=B**2*(2*k+3*(h-l))+B*(2*a+3*b)+2*x+3*y
        C[value,c,d]+=1
    count=0
    for r in range(h):
        qa=3*(2*h*B**2+2*r)-1
        qb=3*(3*h*B**2-3*r)-1
        dormant=9*h*B**2+qa
        T=dormant+6*B**2+6*B+10
        codes=Counter()
        for (v,i,j),num in C.items():
            codes[3*v+qa*(1-i)+qb*j]+=num
        for k,m,c in [(0,0,0),(1,0,0),(1,0,1),(1,1,0)]:
            for cost in [dormant+1-9*k*B**2+9*m*B+9*c,
                         dormant-1+6*k*B**2+6*m*B+6*c]:
                assert codes[cost]==1 and T>=cost+5
                count+=1
    return count


def extract(index,q):
    # A full grid, using only an upper bound from the physical red incidences.
    g=inputs(q)[index]
    assert index in (0,2)
    p=1000003
    degree=min(len({e[k] for e in g.edges if e[2]}) for k in range(2))
    assert g.target<=degree<p
    # Use the same physical positions in the yes and no colourings.
    ids=inputs(q)[2].edits([0,3])
    weights={i:2 for i in ids}
    poly=[1]
    fact=[1]
    for k in range(degree+1):
        if k:fact.append(fact[-1]*k%p)
        poly=[(a-k*b)%p for a,b in zip([0]+poly,poly+[0])]
    coef=0
    for y in range(degree+1):
        x=0
        for k in range(degree+1,g.target,-1):
            x=(y*x+poly[k])%p
        denominator=fact[y]*fact[degree-y]*(-1)**(degree-y)
        coef=(coef+x*pow(denominator,-1,p)*det(g,weights,y,p))%p
    expected=0 if index==0 else (g.base.h+1)*pow(2,5*(2*q+1)-3*q,p)%p
    assert coef in (expected,(-expected)%p)
    return dict(case=index,target=g.target,edits=len(ids),points=degree+1,residue=coef)


def run(kind,x,y=0):
    if kind=='graph':return graph(x)
    if kind=='probes':return probes(x,y)
    if kind=='balance':return balance(x)
    if kind=='extract':return extract(x,y)
    raise ValueError(kind)


if __name__=='__main__':
    import json,sys
    print(json.dumps(run(sys.argv[1],*map(int,sys.argv[2:]))))
