"""Independent exhaustive parity/affine-rank checks plus determinant tests."""
from collections import Counter, defaultdict
from itertools import permutations, product
from random import Random
import dyadic_witness as w

R=Random(147)
counts=Counter()
def xor_basis(S):
    S=set(S)-{0}
    out=[]
    while S:
        a=min(S)
        out.append(a)
        S={min(b,b^a) for b in S}-{0}
    return out

def table(edges):
    data=[(0,0)]
    for u,v,c in edges:
        data += [(T^(1<<u)^(1<<v),z+c) for T,z in data]
    return data

def check_graph(n,edges,queries,deep=False):
    data=table(edges)
    # Recover the parity-preserving direction space from physical solutions.
    zero=[i for i,(T,z) in enumerate(data) if not T]
    kernel=[i for i in zero if not data[i][1]%2]
    J=xor_basis(kernel)
    odd=sum(1<<i for i,e in enumerate(edges) if e[2]&1)
    restricted=[sum(((x&y&odd).bit_count()%2)<<j for j,y in enumerate(J)) for x in J]
    rank=len(xor_basis(restricted))
    assert rank%2==0 and len(kernel)==1<<len(J)
    nonconstant=int(len(zero)>len(kernel))
    classes=defaultdict(list)
    for i,(T,z) in enumerate(data):
        classes[T,z%2].append(i)
    counts['graphs']+=1
    seen_removed=set()
    for q,T,t in queries:
        counts['queries']+=1
        valid=[i for i,(p,z) in enumerate(data) if p==T and (z-t)%q==0]
        num=w.parity_count(n,iter(edges),T,t,q)
        assert num==len(valid)%2,(n,edges,q,T,t,num,valid)
        if q<4 or q&(q-1):
            counts['other_moduli']+=1
            continue
        feasible=(T,t%2) in classes
        try:
            keep=w.high_graph(n,iter(edges),T,t,q)
        except ValueError:
            assert not feasible
            counts['inconsistent']+=1
            continue
        assert feasible
        if rank<q-2:
            assert keep is None
            if deep:assert w.high_witness(n,edges,T,t,q) is None
            counts['low']+=1
            continue
        assert keep is not None and 0<keep<1<<len(edges)
        counts['high_lambda_'+str(nonconstant)]+=1
        removed=((1<<len(edges))-1)^keep
        seen_removed.add(removed)
        assert removed.bit_count()==len(J)-(q-2)
        families=Counter(i&removed for i in valid)
        completions=Counter(i&removed for i in classes[T,t%2])
        assert len(completions)==1<<removed.bit_count()
        assert all(c==1<<(q-2) for c in completions.values())
        assert families.keys()==completions.keys() and all(c%2 for c in families.values())
        counts['assignment_fibres']+=len(families)
        counts['all_even']+=int(not num)
        if deep or counts['queries']%9==0:
            x=w.high_witness(n,iter(edges),T,t,q)
            assert x in valid and x&removed==0
            counts['recovered']+=1
        if deep:
            # Force an arbitrary subset of physical edges, including old tree edges.
            A=R.randrange(1<<len(edges))
            required=A&R.randrange(1<<len(edges))
            t0,c0=data[required]
            expect=sum(i&A==required for i in valid)%2
            remaining=[e for j,e in enumerate(edges) if not (A>>j&1)]
            assert w.parity_count(n,remaining,T^t0,t-c0,q)==expect
            counts['arbitrary_fixed']+=1

def slow_product(x,y):
    out=0
    for i in range(x.bit_length()):
        if x>>i&1:out^=y<<i
    return out
def det_tests():
    for n in range(7):
        for _ in range(40):
            A=[[R.choice((0,0,0,R.randrange(256))) for _ in range(n)] for _ in range(n)]
            val=0
            for p in permutations(range(n)):
                m=1
                for i,j in enumerate(p):m=slow_product(m,A[i][j])
                val^=m
            assert w.det(A)==val
            counts['leibniz']+=1

def main():
    det_tests()
    for vals in product((None,0,1,-1,2),repeat=5):
        E=[(a,b,z) for (a,b),z in zip([(0,0),(1,1),(0,1),(0,1),(1,0)],vals) if z is not None]
        check_graph(2,E,[(4,T,t) for T in (0,3) for t in range(4)])
    print('exhaustive',counts,flush=True)
    for j in range(240):
        n=R.randrange(1,9)
        E=[(R.randrange(n),R.randrange(n),R.choice([R.randrange(-15,16),-2**300+3,2**512,0,-1,1])) for _ in range(R.randrange(13))]
        v,z=R.choice(table(E))
        qs=[(4,v,z),(8,v,z+2),(R.choice([1,2,3,5,7,8,16]),R.randrange(1<<n),R.randrange(-15,16))]
        check_graph(n,E,qs,True)
    for q in (4,8,16):
        for E in ([(0,1,1)]*(q-1),[(1,1,-1)]*(q-1)):
            check_graph(2,E,[(q,0,0),(q,0,2-q)],True)
    for E in ([(0,1,1)]*13,[(1,1,-1)]*13,
              [(0,0,0),(1,2,1),(2,1,2),(1,2,-2)]+[(0,0,1)]*8):
        check_graph(3,E,[(q,0,t) for q in (4,8) for t in range(q)],True)
    print('combined',counts)

if __name__=='__main__':
    main()
