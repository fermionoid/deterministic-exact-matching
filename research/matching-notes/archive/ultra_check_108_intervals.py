"""Check local circle implication by matching enumeration, without contracting triples."""
from itertools import combinations
from ultra_check_108_blocks import crossing,matchings,ring,steps,edge

def star():
    R=list(range(10))
    A=[(0,5)]+[(i,10-i) for i in range(1,5)]
    w=dict.fromkeys(ring(R),0)
    w.update(zip(A,[6,-3,6,1,-2]))
    rows=[(tuple(i for i,a in enumerate(A) if a in m),sum(w[a] for a in m)) for m in matchings(w)]
    assert len(rows)==7 and min(c for _,c in rows)==0
    assert min((c,s) for s,c in rows if 2 in s)==(8,(0,1,2,3,4))
    ds=crossing(R,A)[0]
    assert max((sum(w[A[i]] for i in s),sorted(s)) for s in ds if 2 in s)==(7,[2,3])
    trials=[]
    for j in range(10):
        for size in range(1,10,2):
            I={(j+t)%10 for t in range(size)}
            inside={i for i,e in enumerate(A) if set(e)<=I}
            out={i for i,e in enumerate(A) if len(I.intersection(e))==1}
            if not {2,3}<=inside or len(out)!=1:continue
            # Remove all the internal chords. Only free ring edges remain.
            V={v for i in inside for v in A[i]}
            E=[a for a in ring(R) if set(a)<=V]
            can={v for a in E for v in a}==V and bool(matchings(E))
            trials.append((j,size,sorted(inside),sum(w[A[i]] for i in inside) if can else None))
    assert len(trials)==8 and [s for _,_,_,s in trials if s is not None]==[2,2]
    print("star",rows,trials)

def pairings(V):
    if not V:
        yield ()
    else:
        for j in range(1,len(V)):
            for tail in pairings(V[1:j]+V[j+1:]):
                yield ((V[0],V[j]),)+tail

def istree(A):
    groups=list(range(len(A)))
    for i,j in combinations(range(len(A)),2):
        a,b=A[i]
        x,y=A[j]
        if a<x<b<y:
            p,q=groups[i],groups[j]
            if p==q:return False
            groups=[p if t==q else t for t in groups]
    return len(set(groups))==1

def scan(n):
    R=list(range(2*n))
    C=ring(R)
    masks=[sum(1<<((i+t)%(2*n)) for t in range(length))
           for length in range(3,2*n-2,2) for i in range(2*n) if i+length<=2*n-1]
    # Enumerate one shore per cut by avoiding the last point.
    cuts={edge(a,b):{j for j,I in enumerate(masks) if ((I>>a)^(I>>b))&1}
          for a,b in combinations(R,2)}
    trees=badrows=0
    for A in pairings(tuple(R)):
        if not istree(A):continue
        trees+=1
        if n==1:continue
        assert not set(C)&set(A)
        tight={j for j in range(len(masks)) if sum(j in cuts[e] for e in A)==1}
        for m in matchings(C+list(A)):
            if not (0<len(set(m)&set(A))<n):continue
            badrows+=1
            assert any(sum(j in cuts[e] for e in m)>1 for j in tight),(A,m)
    print("size,trees,excluded partial matchings",n,trees,badrows)

if __name__=="__main__":
    star()
    for n in range(1,8):scan(n)

