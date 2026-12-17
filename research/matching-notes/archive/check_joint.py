"""Deterministic checks for the simultaneous-isolation lemma and cancellation family."""
from random import Random
from joint_isolation import joint_isolate

def score(x,b):
    t = 0
    while x:
        bit = x&-x
        t += b[bit.bit_length()-1]
        x ^= bit
    return t

def test(fams, m):
    def oracle(f):
        return lambda w: max(f, key=lambda v:score(v,w))
    x,b,steps = joint_isolate(m,[oracle(f) for f in fams])
    assert min([0]+b)>=0 and max([0]+b)<=len(fams)
    assert b == [sum((v>>j)&1 for v in x) for j in range(m)]
    assert steps<=m*len(fams)**2
    for v,f in zip(x,fams):
        assert v in f
        assert all(score(u,b)<score(v,b) for u in f if u!=v)
    return b,steps

def trap(q, split):
    B=2*q+1
    n=24*q
    edges=[]
    N=n
    def chain(u,v,a):
        nonlocal N
        if not split:
            edges.append((u,v,a))
            return
        nodes=[u]+list(range(N,N+2*a))+[v]
        N+=2*a
        for i,(r,s) in enumerate(zip(nodes,nodes[1:])):
            edges.append((r,s,int(i%2==0 and i<2*a)))
    for i in range(n):
        chain(i,(i+1)%n,B)
    first=len(edges)
    for i in range(4*q):
        a=6*i+int(i>=2*q)
        chain(a,a+3,B+1 if i%(2*q)<q else 0)
    # Visit original vertices in order and each path interior just after its start.
    before=[[] for _ in range(n)]
    for u,v,a in edges:
        if u<n:
            start=u
        if v>=n:
            before[start].append(v)
    renumber={v:i for i,v in enumerate(t for j in range(n) for t in [j]+before[j])}
    edges=[(renumber[u],renumber[v],a) for u,v,a in edges]
    return N,edges,first,12*q*B

def matchings(n,edges,deleted=0,forbid=0,pin=0):
    adj=[[] for _ in range(n)]
    remaining=(1<<n)-1-deleted
    if pin&forbid:
        return
    for e,(u,v,a) in enumerate(edges):
        mark=1<<e
        if mark&pin:
            p=(1<<u)|(1<<v)
            if remaining&p!=p:
                return
            remaining ^= p
        elif not mark&forbid:
            adj[u].append((1<<v,mark))
            adj[v].append((1<<u,mark))
    if bin(remaining).count("1")%2:
        return
    todo=[(remaining,pin)]
    while todo:
        mask,M=todo.pop()
        if not mask:
            yield M
            continue
        bit=mask&-mask
        rem=mask^bit
        for v,e in adj[bit.bit_length()-1]:
            if v&rem:
                todo.append((rem^v,M|e))

def run(q,k,split,randoms):
    n,edges,first,r=trap(q,split)
    c=[a for u,v,a in edges]
    m=len(edges)
    p=q-k
    orig=list(matchings(n,edges))
    assert len(orig)==2*4**q
    exact=[M for M in orig if score(M,c)==r]
    assert len(exact)==2 and exact[0]^exact[1]==(1<<first)-1 and first%4==0
    # A single alternating cycle of length divisible by 4 reverses determinant sign.
    op=[(1<<i,0,0) for i in range(n)]+[(0,1<<i,0) for i in range(m)]+[(0,0,1<<i) for i in range(m)]
    work=[(0,0,0)]
    if k==1:
        work+=op
    for i in range(randoms):
        D=F=P=0
        for d,f,g in rng.sample(op,rng.randint(1,k)):
            D|=d
            F|=f
            P|=g
        work.append((D,F,P))
    fs=[]
    fees={M:score(M,c) for M in orig}
    for D,F,P in work:
        groups={}
        stream=matchings(n,edges,D,F,P) if D else (M for M in orig if not M&F and M&P==P)
        for M in stream:
            groups.setdefault(fees[M] if M in fees else score(M,c),[]).append(M>>first)
        levels=sorted(groups)
        for t in levels[:p]+levels[-p:]:
            fs.append(groups[t])
            assert len(set(groups[t]))==len(groups[t])
    # Merge identical projected families in this test to shorten the oracle run.
    distinct=sorted(set(tuple(sorted(f)) for f in fs))
    b,step=test(distinct,m-first)
    h=[len(distinct)]*first+[len(distinct)-v for v in b]
    assert score(exact[0],h)==score(exact[1],h)
    return (q,k,split,n,m,len(orig),len(work),len(fs),len(distinct),step)

if __name__=="__main__":
    rng=Random(45209)
    updates=0
    for _ in range(600):
        m=rng.randrange(1,16)
        families=[list(dict.fromkeys(rng.randrange(1<<m) for j in range(rng.randrange(1,25)))) for i in range(rng.randrange(1,14))]
        updates+=test(families,m)[1]
    print("random families, updates",600,updates)
    print("q k expanded n m #PM #restrictions #nonempty layers #projections #updates")
    for q,k in [(1,0),(2,1),(3,1),(3,2),(4,2),(5,3)]:
        for split in [False,True]:
            print(*run(q,k,split,40 if k>=2 else 0),flush=True)
