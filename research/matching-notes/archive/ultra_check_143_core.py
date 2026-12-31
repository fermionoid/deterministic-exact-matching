"""Exact rejection certificate for up to eight vertices and labels 1..m.
All computations use integers. Run with assertions enabled.
"""
from itertools import combinations,product,permutations
from math import isqrt
from functools import lru_cache
@lru_cache(None)
def field(d):
    # Find a prime field and primitive d-th root for rigorous rejections.
    for k in range(1_000_000,2_000_000):
        p=k*d+1
        if not any(p%i==0 for i in range(2,isqrt(p)+1)):
            for r in range(2,100):
                a=pow(r,k,p)
                if pow(a,d,p)==1 and all(pow(a,j,p)!=1 for j in range(1,d)):
                    return p,[None]+[pow(1-pow(a,j,p),-1,p)for j in range(1,d)]
    assert False

def pairsum(allowed,d):
    p,F=field(d)
    return {e:F[e[0]%d]*F[e[1]%d]%p for e in combinations(allowed,2)}

def doubles(d):
    p,F=field(d)
    T=pairsum(range(1,d),d)
    for (a,x),(b,y) in combinations(T.items(),2):
        if set(a)&set(b):continue
        assert x!=y
        if (x+y)%p==0:yield (a,b)

def bases(d):
    p,F=field(d)
    T=pairsum(range(1,d),d)
    seek={}
    for t,v in T.items():seek.setdefault(v,[]).append(t)
    for (a,x),(b,y) in combinations(T.items(),2):
        if set(a)&set(b):continue
        for c in seek.get((x+y)%p,()):
            if not set(c)&set(a+b):yield (a,b,c)

def local(D,B,c,lower=1):
    z=next(x for x in B if c in x)
    other=sum(z)-c
    p,F=field(c)
    v=F[D%c]*F[other%c]%p
    T=pairsum(sorted(set(range(lower,D))-{0}-set(sum(B,()))),c)
    lookup={}
    for t,w in T.items():lookup.setdefault(w,[]).append(t)
    for s in (-1,1):
        for q in lookup.get((s*v)%p,[]):yield (q,)
        for t,x in T.items():
            for u in (-1,1):
                for q in lookup.get((s*v+u*x)%p,[]):
                    if not set(q)&set(t) and t<q:yield t,q

def sign(M):
    return (-1)**sum(a<c<b<d or c<a<d<b for (a,b),(c,d) in combinations(M,2))

def quartet(B,flip):
    # K4 permutations allow arbitrary pair permutation and any even number
    # of reversals inside pairs. Try one representative of each parity.
    a,b,c=B
    if flip:a=a[::-1]
    return dict(zip([(0,1),(2,3),(0,3),(1,2),(0,2),(1,3)],a+b+c))

def arms(E):
    u,v=sorted(set(range(4))-set(E))
    return [(i,4+j,sign([E,(i,4),(j,5)])) for i,j in ((u,v),(v,u))]

def force(T,H):
    # The first s rows in T have a prescribed list of extra completions.
    if not T:
        yield H
        return
    e,opts=T[0]
    ports=arms(e)
    for pairs in opts:
        for use in permutations(ports,len(pairs)):
            for flags in product((0,1),repeat=len(pairs)):
                A=list(H)
                for (i,j,_),ab,f in zip(use,pairs,flags):
                    x,y=ab[::1-2*f]
                    if A[i] not in (0,x) or A[j] not in (0,y):break
                    A[i],A[j]=x,y
                else:
                    nz=[a for a in A if a]
                    if len(set(nz))==len(nz):yield from force(T[1:],A)

def subsets(xs):
    out=[0]
    for v in xs:out.extend([u+v for u in out])
    return out

def final(D,B,T):
    # Evaluate at a deterministic integer in a field of characteristic 2^61-1.
    M=2**61-1;t=314159
    for i in range(1,D+1):assert pow(t,i,M)!=1
    w=[0]+[pow(1-pow(t,i,M),-1,M)for i in range(1,D+1)]
    c0=(w[B[0][0]]*w[B[0][1]]+w[B[1][0]]*w[B[1][1]]-w[B[2][0]]*w[B[2][1]])*w[D]%M
    allowed=set(range(1,D))-set(sum(B,()))
    count=hits=0
    for flip in range(2):
        Q=quartet(B,flip)
        terms=[(i,j,s*w[x]) for e,x in Q.items() for i,j,s in arms(e)]
        fixed=[(e,T[c]) for e,c in Q.items() if c in T]
        for H in force(fixed,[0]*8):
            un=[i for i,a in enumerate(H) if not a]
            rem=sorted(allowed-set(H))
            # An unused position may be filled by an arbitrary unused label:
            # its monomials can still be omitted. 0 is a padding symbol.
            rem.extend([0]*(len(un)-len(rem)))
            for pad in permutations(rem,len(un)):
                count+=1
                for i,x in zip(un,pad):H[i]=x
                costs=[a*w[H[i]]*w[H[j]]%M for i,j,a in terms if H[i] and H[j]]
                k=len(costs)//2
                A={(-c0-v)%M for v in subsets(costs[:k])}
                if any(u%M in A for u in subsets(costs[k:])):
                    hits+=1
                    if hits==1:print('collision',D,Q,H)
    return count,hits

def two_core(D,B,T):
    # All surviving doubles have their two largest residues opposite
    # in K4. Each requires two further completions, fixing all eight arms.
    assert all(len(a)==2 for opts in T.values() for a in opts)
    assert set(T)==set(B[1])
    M=2**61-1;t=314159
    w=[0]+[pow(1-pow(t,i,M),-1,M)for i in range(1,D+1)]
    c0=sum(w[x]*w[y] for x,y in B)*w[D]%M
    count=0
    for flip in range(2):
        Q=quartet(B+((0,0),),flip)
        fixed=[(e,T[c]) for e,c in Q.items() if c in T]
        for H in force(fixed,[0]*8):
            assert all(H)
            rem=sorted(set(range(1,D))-set(H)-set(sum(B,())))
            assert len(rem)>=2
            for a,b in permutations(rem,2):
                count+=1
                full=quartet(B+((a,b),),flip)
                costs=[s*w[x]*w[H[i]]*w[H[j]]%M for e,x in full.items() for i,j,s in arms(e)]
                A={(-c0-u)%M for u in subsets(costs[:6])}
                assert not any(v%M in A for v in subsets(costs[6:]))
    return count

def check_quartet():
    # Direct audit of the orbit reduction over all 6! vertex-edge labels.
    pairs=list(combinations(range(4),2))
    B=((1,2),(3,4),(5,6))
    def std(D):
        return tuple(sorted(tuple(sorted((D[e],D[tuple(sorted(set(range(4))-set(e)))])))
                            for e in pairs if 0 in e))
    covered=set()
    for f in range(2):
        Q=quartet(B,f)
        for P in permutations(range(4)):
            D={tuple(sorted((P[i],P[j]))):a for (i,j),a in Q.items()}
            covered.add(tuple(D[e] for e in pairs))
    assert covered=={r for r in permutations(range(1,7)) if std(dict(zip(pairs,r)))==B}
    assert len(covered)==48

def main():
    check_quartet()
    dx=dy=0
    for D in range(5,28):
        for B in doubles(D):
            dx+=1
            T={c:list(local(D,B,c)) for c in sum(B,()) if 2*c>D}
            if not all(T.values()):continue
            dy+=1
            print('two',D,B,two_core(D,B,T))
    print('two roots, survive first local check',dx,dy)
    tests=passed=0
    for D in range(7,28):
        rows=list(bases(D))
        tests+=len(rows)
        for B in rows:
            T={c:list(local(D,B,c)) for c in sum(B,()) if 2*c>D}
            if not all(T.values()):continue
            passed+=1
            if D==24:
                R=tuple(tuple(D-x for x in pair) for pair in B)
                assert 21 in sum(R,()) and not list(local(D,R,21,D-27))
                print('reverse',D,B)
                continue
            count,hits=final(D,B,T)
            print('last',D,B,count,hits,flush=True)
            assert hits==0
    print('roots, survive first local check',tests,passed)
if __name__=='__main__':main()
