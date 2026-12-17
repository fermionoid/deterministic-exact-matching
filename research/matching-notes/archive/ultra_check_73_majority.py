"""Small-instance comparison of the majority test with full mask enumeration.
The huge sufficient M is replaced ONLY in tests by checking each used inequality.
"""
from random import Random
from collections import Counter,defaultdict
from functools import reduce
from operator import xor

def bits(s):
    while s:
        b=s & -s
        yield b.bit_length()-1
        s ^= b

def mv(rows,s):
    return sum(((r&s).bit_count()&1)<<i for i,r in enumerate(rows))

def solve(rows,t,n):
    pivot={}
    links={}
    for i in range(n):
        tag=mv(rows,1<<i)
        code=1<<i
        while tag:
            h=tag.bit_length()-1
            if h not in pivot:
                pivot[h]=tag,code
                break
            a,c=pivot[h]
            tag^=a
            code^=c
        else:
            links[i]=code
    s0=0
    while t:
        a,c=pivot[t.bit_length()-1]
        t^=a
        s0^=c
    assert not any((s0>>i)&1 for i in links)
    return s0,links

def trial(C,w,T,t,R,c):
    n=len(C)
    assert len({mv(T,1<<i) for i in bits(R)})==1
    assert all((C[i]&R)==((R^(1<<i)) if c else 0) for i in bits(R))
    s0,Z=solve(T,t,n)
    sols=[s0]
    for z in Z.values():
        sols += [s^z for s in sols]
    def h(s):
        return w ^ mv(C,s) ^ (R if c else 0)
    def g(s):
        return s.bit_count()-2*((w^mv(C,s))&s).bit_count()
    values={s:g(s) for s in sols}
    truth=0 in values.values()
    def fill(s):
        weight=values[s]
        if weight==0:
            return s
        eligible=R&~s&(h(s) if weight>0 else ~h(s))
        if eligible.bit_count() < (1<<s.bit_count())+s.bit_count():
            return None
        bycol=defaultdict(list)
        for i in bits(eligible):
            bycol[mv(C,1<<i)&s].append(i)
        out=s
        need=abs(weight)//2
        for group in bycol.values():
            while need and len(group)>=2:
                out |= (1<<group.pop()) | (1<<group.pop())
                need-=1
        assert need==0 and mv(T,out)==t and g(out)==0 and truth
        return out
    samples=[s0]+[s0^z for z in Z.values()]
    if any(fill(s) is not None for s in samples):
        return 'sample'
    majority={}
    error={}
    for s in samples:
        m=(2*(h(s)&R).bit_count()>R.bit_count())
        majority[s]=m
        error[s]=R&(h(s)^(-int(m)))
        if (2*error[s].bit_count()>=R.bit_count()) or (int(m)!=int(values[s]<0)):
            return 'insufficient sample gap'
        assert error[s].bit_count()<=(1<<s.bit_count())+2*s.bit_count()
    row=sum((majority[s0]^majority[s0^z])<<i for i,z in Z.items())
    ok=[]
    for s,x in values.items():
        m=majority[s0]^((row&s).bit_count()&1)
        used=[s0^z for i,z in Z.items() if s>>i&1]
        if len(used)%2==0:
            used.append(s0)
        assert len(used)<=1+s.bit_count() and reduce(xor,used)==s
        assert R&(h(s)^(-int(m)))==reduce(xor,(error[z] for z in used))
        if x==0 or (x>0)==bool(m):
            ok.append(s)
    if not ok:
        assert not truth
        return 'both infeasible'
    success=False
    for m in (0,1):
        side=[s for s in ok if majority[s0]^((row&s).bit_count()&1)==m]
        if not side:
            continue
        s=min(side,key=int.bit_count)
        if fill(s) is not None:
            success=True
    if success:
        assert truth
        return 'majority, varying' if row else 'majority, constant'
    return 'insufficient unused points'

def structured(Rsize=20):
    # Extra R bits are symmetric. Enumerate their count rather than 2^R.
    # Forced a,b. Free c,d,e in positions 2,3,4. R is disjoint.
    for flip in (0,1):
        for c in (0,1):
            # Tiny representatives of the orbit. s={a,b,d,e} has g=-4 if flip=0.
            n=5+Rsize
            full=(1<<n)-1
            R=full^31
            C=[8,16,0,16,8]+[(28|R^(1<<i)) if c else 0 for i in bits(R)]
            w=R*c ^ full*flip
            def g(s):
                return s.bit_count()-2*((w^mv(C,s))&s).bit_count()
            samples=[3]+[3^4^(1<<i) for i in range(3,n)]
            assert all(g(s)*(1-2*flip)>0 for s in samples)
            assert all((R&~s)&(w^mv(C,s)^R*c)==(R&~s)*flip for s in samples)
            assert g(27)==-4*(1-2*flip)
            assert g(27 | (15<<5))==0 and Rsize>=20
            # Shortest witness on that side and full equality truth.
            ground=[(s<<2)|3|(((1<<h)-1)<<5) for h in range(Rsize+1)
                    for s in range(8) if (h+s.bit_count())%2==0]
            assert min(s.bit_count() for s in ground if g(s)*(1-2*flip)<=0)==4
            assert min(s.bit_count() for s in ground if g(s)==0)==8
    print('4 structured sign/diagonal cases, side min 4, exact min 8')

if __name__=='__main__':
    structured()
    rng=Random(7302)
    counts=Counter()
    for _ in range(1500):
        n=11
        R=((1<<n)-1)^31
        T=[(1<<n)-1,1,2]
        c=rng.randrange(2)
        w=rng.randrange(1<<n)
        C=[rng.randrange(1<<n)&~(1<<i) for i in range(5)]
        C += [rng.randrange(32) | ((R^(1<<i)) if c else 0) for i in bits(R)]
        counts[trial(C,w,T,6,R,c)]+=1
    # Correlated samples make the majority branch visible in small instances.
    for _ in range(800):
        n=12
        full=(1<<n)-1
        R=full^31
        T=[full,1,2]
        c=rng.randrange(2)
        flip=rng.randrange(2)
        w=(R*c)^(full*flip)
        dep=rng.randrange(8)<<2
        C=[(rng.randrange(32)&~(1<<i)) for i in range(5)]
        C += [dep ^ (((R^(1<<i))|28) if c else 0) for i in bits(R)]
        counts[trial(C,w,T,6,R,c)]+=1
    print(counts)

def small_R_failure():
    # First 2b anchors forced. Then f,d,e followed by |R| duplicates.
    for b in range(1,7):
        for size in (2*b,2*b+1):
            head=(1<<(2*b))-1
            f=1<<(2*b)
            d=f<<1
            e=d<<1
            C=([d]*b+[e]*b+[0,e,d]+[0]*size)
            def g(s):
                return s.bit_count()-2*(s&mv(C,s)).bit_count()
            assert g(head)>0 and g(head|d|f)==g(head|e|f)==2
            assert g(head|d|e)==-2*b-2
            sol=[]
            for mask in range(1<<(3+size)):
                if not mask.bit_count()%2 and g(head|(mask<<(2*b)))==0:
                    sol.append(mask)
            assert bool(sol)==(size>2*b)
    print('small R false-positive boundary checked b=1,...,6')

if __name__=='__main__':
    small_R_failure()
