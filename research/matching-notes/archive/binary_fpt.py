"""Deterministic fixed-parameter algorithm for prescribed-length binary column sums.

Parameter max(0, affine_rank - min(k, m-k)). Constants in the proof are
very large. This is a reference implementation, not a practical guarantee.
Python 3.10+; requires only binary_middle.py and the standard library.

Column lists store binary matrices. Indices and bits start at zero.
"""
from collections import defaultdict
from itertools import combinations
from binary_middle import Basis, OutsideRange, paired, through_first_layer, xor


def bits(v):
    while v:
        b=v&-v
        yield b.bit_length()-1
        v-=b


def act(cols,s):
    return xor(cols[i] for i in bits(s))


def parity(v):
    return v.bit_count()&1


def pack(values):
    return sum(int(v)<<i for i,v in enumerate(values))


def restrict(v,I):
    return pack((v>>i)&1 for i in I)


def submatrix(c,I,J):
    return tuple(restrict(c[j],I) for j in J)


def transpose(c):
    return [pack((a>>i)&1 for a in c) for i in range(len(c))]


def lin(x,y):
    """Basis indices and rows (nonbasis index, kernel vector), and one solution."""
    a=Basis()
    piv=[]
    free=[]
    for i,v in enumerate(x):
        if a.add(v,1<<i):
            piv.append(i)
        else:
            free.append((i,(1<<i)^a.reduce(v)[1]))
    rem,s=a.reduce(y)
    return piv,free,None if rem else s


def sums(basis):
    for m in range(1<<len(basis)):
        yield act(basis,m)


def minimum(x,y,k):
    """Find any <=k columns with prescribed XOR in 2^O(max(0,rank-k)) poly time."""
    if k<0:
        return None
    piv,free,z=lin(x,y)
    if z is None:
        return None
    if z.bit_count()<=k:
        return z
    b=len(piv)-k
    U=0
    F=[]
    for i,v in free:
        support=v^(1<<i)
        if (support&~U).bit_count()>=2:
            F.append(v)
            U|=support
            if U.bit_count()-len(F)>=2*b:
                return next(z^w for w in sums(F) if (z^w).bit_count()<=k)
    groups=defaultdict(list)
    for i,v in free:
        v^=1<<i
        groups[v&~U].append((i,v))
    for i in piv:
        v=1<<i
        groups[v&~U].append((i,v))
    dp={0:0}
    for extra,group in groups.items():
        for i,v in group:
            nxt=dp.copy()
            for r,m in dp.items():
                t=r^v
                u=m|(1<<i)
                if t not in nxt or u.bit_count()<nxt[t].bit_count():
                    nxt[t]=u
            dp=nxt
        if extra:
            dp={r&U:m for r,m in dp.items() if not (r^z)&extra}
    ans=dp.get(z&U)
    return ans if ans is not None and ans.bit_count()<=k else None


def score(c,w,s):
    return s.bit_count()-2*(s&(w^act(c,s))).bit_count()


def side(c,w,T,t,upper):
    """Small-support s, with g<=0 if upper else g>=0. No cap needed."""
    n=len(c)
    if upper:
        w^=(1<<n)-1
    def feasible(keep):
        x=[(T[i]<<n)^(c[i]&keep) for i in bits(keep)]
        y=(t<<n)^(w&keep)^xor(x)
        x+=[v^(1<<i) for v,i in zip(x,bits(keep))]
        return minimum(x,y,keep.bit_count()) is not None
    s=(1<<n)-1
    if not feasible(s):
        return None
    for i in range(n):
        if feasible(s^(1<<i)):
            s^=1<<i
    assert act(T,s)==t and score(c,w,s)>=0
    return s


def extend(c,w,s,R,sign):
    """Try to complete a linear solution using same-sign twin columns on its support."""
    g=score(c,w,s)
    if not g:
        return s
    add=0
    unmatched={}
    for i in bits(R&~s):
        if ((sign>>i)&1)!=int(g>0):
            continue
        a=c[i]&s
        if a in unmatched:
            add|=(1<<unmatched.pop(a))|(1<<i)
            if add.bit_count()==abs(g):
                return s|add
        else:
            unmatched[a]=i
    return None


FALLBACK=object()


def reservoir(c,w,T,t,s0,free,R,same):
    """Try the symmetric-set proof. A small R may require the rank fallback."""
    base=w^(R if same else 0)
    slopes=0
    for i,s in [(-1,s0)]+[(j,s0^z) for j,z in free]:
        sign=base^act(c,s)
        sol=extend(c,w,s,R,sign)
        if sol is not None:
            return sol
        maj=int(2*(sign&R).bit_count()>R.bit_count())
        if i<0:
            constant=maj
        elif constant!=maj:
            slopes|=1<<i
    # lambda=constant + dot(slopes,s); s0 has no free coordinates.
    labels=[(a<<1)|((slopes>>i)&1) for i,a in enumerate(T)]
    ok=False
    for val in (0,1):
        s=side(c,w,labels,(t<<1)|(constant^val),upper=not val)
        if s is not None:
            ok=True
            sol=extend(c,w,s,R,base^act(c,s))
            if sol is not None:
                return sol
    return FALLBACK if ok else None


def polar(c):
    n=len(c)
    return [v^a^((1<<n)-1)^(1<<i) for i,(v,a) in enumerate(zip(c,transpose(c)))]


def groups(c,w,T,H,tour):
    out=defaultdict(list)
    rows=None if tour else transpose(c)
    for i in bits(((1<<len(c))-1)^H):
        key=(T[i],c[i]&H, (w>>i)&1 if tour else rows[i]&H)
        out[key].append(i)
    return list(out.values())


def star(parts):
    return [(1<<I[0])|(1<<j) for I in parts for j in I[1:]]


def greedy_blocks(c,w,T,s0,tour):
    """Use only a star basis within each group. Cubic tests take up to three vectors."""
    H=s0
    beta=w^act(c,s0)
    Q=None if tour else polar(c)
    blocks=[]
    while True:
        parts=groups(c,beta,T,H,tour)
        basis=star(parts)
        if tour:
            z=next((xor(J) for a in (1,2,3) for J in combinations(basis,a)
                    if score(c,beta,xor(J))%8),None)
        else:
            z=next((x|y for x in basis for y in basis if parity(x&act(Q,y))),None)
        if z is None:
            return blocks,parts
        I=tuple(i for p in parts for i in p if (z>>i)&1)
        if tour:
            assert len(I) in (4,6)
        blocks.append(I)
        H|=z


def homogeneous(c,w,T,s0,blocks):
    """Greedy finite Ramsey bound. If output is short the input is parameter-bounded."""
    beta=w^act(c,s0)
    if not blocks:
        return []
    d=defaultdict(list)
    for I in blocks:
        key=(submatrix(c,I,I),restrict(beta,I),tuple(T[i] for i in I),tuple(c[i]&s0 for i in I))
        d[key].append(I)
    left=max(d.values(),key=len)
    seq=defaultdict(list)
    while len(left)>=2:
        I=left[0]
        p=defaultdict(list)
        for J in left[1:]:
            p[submatrix(c,I,J),submatrix(c,J,I)].append(J)
        color=max(p,key=lambda a:len(p[a]))
        seq[color].append(I)
        left=p[color]
    if not seq:
        return left
    return max(seq.values(),key=len)+left


def walk(F,W,beta,goal,limit):
    """Shortest closed walk from 0 of a specified nonzero score within the limit."""
    layer={(0,0):()}
    masks=range(1<<len(F))
    for _ in range(limit):
        nxt={}
        for (u,g),path in layer.items():
            w=beta^act(W,u)
            for v in masks:
                val=g+score(F,w,v)
                if u==v and val==goal:
                    return path+(v,)
                if (u^v,val) not in nxt:
                    nxt[u^v,val]=path+(v,)
        layer=nxt
    return None


def amplify(c,w,T,t,s0,free,seq,tour):
    if len(seq)<2:
        return FALLBACK
    I,J=seq[:2]
    D=submatrix(c,I,I)
    A=submatrix(c,I,J)
    B=submatrix(c,J,I)
    F=[a^d for a,d in zip(A,D)]
    W=[a^b for a,b in zip(A,B)]
    for i,v in enumerate(W):
        if not (v>>i)&1:
            assert not tour
            R=xor(1<<p[i] for p in seq)
            return reservoir(c,w,T,t,s0,free,R,(A[i]>>i)&1)
    g=score(c,w,s0)
    delta=4 if tour else 2
    beta=restrict(w^act(c,s0),I)
    steps=walk(F,W,beta,-delta if g>0 else delta,min(len(seq),16))
    if steps is None or (abs(g)//delta)*len(steps)>len(seq):
        return FALLBACK
    out=s0
    for block,v in zip(seq,steps*(abs(g)//delta)):
        out|=xor(1<<block[i] for i in bits(v))
    assert act(T,out)==t and not score(c,w,out)
    return out


def systematic(directions):
    """Reduce (encoded vector, preimage) pairs, retaining both in the new basis."""
    a=[]
    for v,z in directions:
        for p,w,x in a:
            if v&p:
                v^=w
                z^=x
        assert v
        p=v&-v
        a=[(q,w^v,x^z) if w&p else (q,w,x) for q,w,x in a]
        a.append((p,v,z))
    return [(v,z) for p,v,z in a]


def exact_affine(n,directions,offset):
    """Weight n in an affine space on 2n bits. Cost depends on distinct heavy columns."""
    groups=defaultdict(int)
    for j in range(2*n):
        a=pack((v>>j)&1 for v,_ in directions)
        groups[a]|=1<<j
    heavy=[(a,P) for a,P in groups.items() if a.bit_count()>=2]
    dp={(0,(groups[0]&offset).bit_count()):0}
    for i,(_,z) in enumerate(directions):
        mask=pack((a>>i)&1 for a,P in heavy)
        single=groups[1<<i]
        x=(single&offset).bit_count()
        y=single.bit_count()-x
        nxt={}
        for (a,total),s in dp.items():
            nxt[a,total+x]=s
            nxt[a^mask,total+y]=s^z
        dp=nxt
    for (a,total),s in dp.items():
        for j,(_,P) in enumerate(heavy):
            x=(P&offset).bit_count()
            total+=P.bit_count()-x if a>>j&1 else x
        if total==n:
            return s
    return None


def cubic_dp(c,w,s0,free,parts):
    n=len(c)
    def encode(v):
        b=act(c,v)
        return (v^b)|(b<<n)
    V=star(parts)
    dirs=systematic((encode(v),v) for v in V)
    space=Basis(V)
    complement=[z for _,z in free if space.add(z,0)]
    for d in sums(complement):
        v=s0^d
        offset=encode(v)^((1<<n)-1)^w^(w<<n)
        z=exact_affine(n,dirs,offset)
        if z is not None:
            ans=v^z
            assert score(c,w,ans)==0
            return ans
    return None


def tournament(c,w,T,t):
    """Internal. Requires zero diagonal, c+c^T=I+J and Ts=t forcing even weight."""
    T=[(v<<1)|((w>>i)&1) for i,v in enumerate(T)]
    t<<=1
    piv,free,s0=lin(T,t)
    if s0 is None or not score(c,w,s0):
        return s0
    blocks,parts=greedy_blocks(c,w,T,s0,True)
    seq=homogeneous(c,w,T,s0,blocks)
    value=amplify(c,w,T,t,s0,free,seq,True)
    return cubic_dp(c,w,s0,free,parts) if value is FALLBACK else value


def low_polar(c,w,T,t,s0,free):
    """Internal. Zero diagonal and even weight required. s0, free come from lin."""
    n=len(c)
    Q=polar(c)
    # Signatures of the polar pairings with a basis of the kernel.
    labels=[pack(parity(v&z) for _,z in free) for v in Q]
    basis=Basis()
    signatures=[a for _,z in free if basis.add((a:=act(labels,z)),0)]
    d=len(free)
    T2=[(b<<d)|a for a,b in zip(labels,T)]
    piv,nonpiv,_=lin(T2,0)
    # Form M with rows in span(T2), M+M^T=Q. Free kernel vectors are
    # e_j + pivots. On the pivot block take strict upper triangle.
    M=[0]*n
    earlier=0
    for i in piv:
        u=Q[i]&earlier
        M[i]=u^xor(1<<j for j,z in nonpiv if parity(z&(Q[i]^u)))
        earlier|=1<<i
    for j,z in nonpiv:
        M[j]=act(M,z^(1<<j))
    assert all(a^b==v for a,b,v in zip(M,transpose(M),Q))
    diag=pack((a>>i)&1 for i,a in enumerate(M))
    D=[a^m^((1<<i)&diag) for i,(a,m) in enumerate(zip(c,M))]
    base=act(T2,s0)
    for x in sums(signatures):
        t2=base^x
        _,_,s=lin(T2,t2)
        sol=tournament(D,w^act(M,s)^diag,T2,t2)
        if sol is not None:
            return sol
    return None


def masks(c,w,T,t):
    """Solve Ts=t, score=0. T must imply that all solutions have even weight."""
    piv,free,s0=lin(T,t)
    if s0 is None:
        return None
    if parity(s0) or any(parity(z) for _,z in free):
        raise ValueError("mask parity must be even")
    diag=pack((v>>i)&1 for i,v in enumerate(c))
    c=[a^((1<<i)&diag) for i,a in enumerate(c)]
    w^=diag
    if not score(c,w,s0):
        return s0
    blocks,parts=greedy_blocks(c,w,T,s0,False)
    seq=homogeneous(c,w,T,s0,blocks)
    sol=amplify(c,w,T,t,s0,free,seq,False)
    if sol is FALLBACK:
        sol=low_polar(c,w,T,t,s0,free)
    assert sol is None or (act(T,sol)==t and score(c,w,sol)==0)
    return sol


def reduce_to_masks(x,k,y):
    """Return a mask instance and its decoding for the given pairing. Requires d>=k."""
    pairs,rest,defect=paired(x,k)
    basis=Basis(x[i]^x[j] for i,j in pairs)
    origin=x[0]
    nxt=k
    for v in x:
        if basis.add(v^origin,1<<nxt):
            nxt+=1
    rem,target=basis.reduce(y^(origin if k&1 else 0))
    if rem:
        return None
    cols=[basis.reduce(x[i]^origin)[1] for i in [i for i,_ in pairs]+rest]
    rhs=target^xor(cols[:k])
    c=[v&((1<<k)-1) for v in cols]
    w=(rhs&((1<<k)-1))^(((1<<len(rest))-1)<<k)
    labels=[((v>>k)<<1)|1 for v in cols]
    t=(rhs>>k)<<1
    def decode(s):
        a=w^act(c,s)
        ids=[j for i,j in enumerate(rest,k) if (s>>i)&1]
        for i,p in enumerate(pairs):
            if s>>i&1:
                if a>>i&1:
                    ids.extend(p)
            else:
                ids.append(p[(a>>i)&1])
        assert len(ids)==k and xor(x[i] for i in ids)==y
        return ids
    return (c,w,labels,t),decode


def solve(columns,k,y):
    x=tuple(columns)
    try:
        return through_first_layer(x,k,y)
    except OutsideRange:
        pass
    m=len(x)
    if k>m-k:
        u=solve(x,m-k,y^xor(x))
        if u is None:
            return None
        omitted=set(u)
        return [i for i in range(m) if i not in omitted]
    problem=reduce_to_masks(x,k,y)
    if problem is None:
        return None
    args,decode=problem
    s=masks(*args)
    return None if s is None else decode(s)

