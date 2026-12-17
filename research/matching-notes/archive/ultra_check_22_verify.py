"""Independent integer checks of examples and a synchronous simulation of section 3."""
from ultra_check_22_core import Graph, bits, trees, show
from itertools import combinations
from ultra_check_22_lock import lock
from ultra_check_22_probe import family


def example(name):
    if name=='lock':return Graph(16,lock(7,[1],[0]))
    if name=='noleaf':return Graph(16,family(8))
    if name=='overlap':
        weights=[3,0,2,1,0,2,2]
        extra=[(2,12,2,1),(4,6,0,0),(1,3,0,1),(1,11,0,1),(6,10,0,1),
               (5,11,0,0),(12,0,0,1),(4,0,-1,1),(4,13,4,0),(9,3,6,1)]
    elif name=='trap':
        weights=[4,0,1,0,0,5,1]
        extra=[(13,3,-3,0),(10,8,0,1),(3,1,5,1),(11,5,2,1),
               (12,0,0,1),(13,11,0,0),(4,9,3,0),(12,1,0,0),(2,4,0,0)]
    else:raise ValueError(name)
    return Graph(14,[(2*i,2*i+1,0,0) for i in range(7)]+
                [(2*i+1,(2*i+2)%14,w,int(i==0)) for i,w in enumerate(weights)]+extra)


def enumerate_matchings(g,U):
    if not U:
        yield 0
        return
    x=(U&-U).bit_length()-1
    for y,e in g.adj[x]:
        if U>>y&1:
            for F in enumerate_matchings(g,U^g.mask[e]):
                yield F|1<<e


def independent(g,verbose=False):
    """Raw enumeration, ordinary pair comparison, sets of (start,length)."""
    def key(F):
        return sum(g.edges[e][2] for e in bits(F)),F
    def label(F):
        return sum(g.edges[e][3] for e in bits(F))%2
    def opt(U):
        m=list(enumerate_matchings(g,U))
        cand=[min((f for f in m if label(f)==t),default=None,key=key) for t in [0,1]]
        assert tuple(None if f is None else key(f)[0]*(1<<g.m)+f for f in cand)==g.opts(U)
        return m,cand
    pm,vals=opt(g.U)
    x,y=sorted(vals,key=key)
    strict=True
    n,A,B,X,Y,qq,dd=g.status()
    assert set(bits(x^y))==set(X+Y)
    Q,D=set(),set()
    print('PM count, optimal costs and edges',len(pm),[(key(f)[0],list(bits(f))) for f in [x,y]])
    for i in range(n):
        P=x
        for l in range(1,n+1):
            j=(i+l-1)%n
            P ^= 1<<X[j]
            if l>1:P ^= 1<<Y[j-1]
            m,k=opt(g.U^1<<A[i]^1<<B[j])
            if min(m,key=key)==P:D.add((i,l))
            z=k[label(P)]
            strict &= all(key(z)[0]<key(F)[0] for F in m if F!=z and label(F)==label(P))
            strict &= all(key(min(m,key=key))[0]<key(F)[0] for F in m if F!=min(m,key=key))
            if z==P:Q.add((i,l))
            if verbose and (i,l) in ((0,3),(1,6),(3,5)):
                print('rejected interval start,length',i,l,'label',label(P),
                      'P',key(P)[0],list(bits(P)),'better',key(z)[0],list(bits(z)))
            assert bool(qq[i]>>(l-1)&1)==((i,l) in Q)
            assert bool(dd[i]>>(l-1)&1)==((i,l) in D)
    _,T=trees(qq,dd)
    roots=[]
    for t in range(3):
        A={(i,1) for i in range(n)} if not t else D.copy()
        # Set closure, without the bit arithmetic used in the search.
        while True:
            add={(i,l) for i,l in Q-A if any((i,a) in A and ((i+b)%n,l-b) in A
                 for a in range(1,l) for b in (range(1,a+1) if t==2 else [a]))}
            if not add:break
            A.update(add)
        assert A=={(i,l+1) for i in range(n) for l in bits(T[t][i])}
        roots.append(sorted(i for i,l in A if l==n))
    for i in range(n):
        print(i, ''.join('D' if (i,l) in D else 'A' if T[0][i]>>(l-1)&1
                  else 'B' if T[1][i]>>(l-1)&1 else 'C' if T[2][i]>>(l-1)&1
                  else '+' if (i,l) in Q else '.' for l in range(1,n+1)))
    print('roots',roots,'strict interval comparisons',strict)
    return roots


def section3(g):
    """Exact synchronous updates. The true odd optimum is used only for the final assertion."""
    opt=g.opts(g.U)
    if all(c is None for c in opt):
        print('no perfect matching')
        return []
    x=g.matching(min(c for c in opt if c is not None))
    wanted=1-g.parity(x)
    S={}
    by_end={}
    for e,mask in enumerate(g.mask):
        by_end.setdefault(mask,[]).append(e)
    for u,v in combinations(range(g.N),2):
        holes=1<<u | 1<<v
        candidates=[c for c in g.opts(g.U^holes) if c is not None]
        if candidates:
            c=min(candidates)
            S[holes,g.parity(g.matching(c))]=c
    def support(z):
        v=0
        for e in bits(z):v|=g.mask[e]
        return v
    def comps(z):
        while z:
            c=z&-z
            z^=c
            touched=support(c)
            while True:
                new=0
                for e in bits(z):
                    if touched&g.mask[e]:new|=1<<e
                if not new:break
                c|=new
                z^=new
                touched|=support(new)
            yield c
    best=None
    trace=[]
    for step in range(g.N+1):
        vals=[]
        for (h,p),score in S.items():
            f=g.matching(score)
            assert g.parity(f)==p
            for e in by_end.get(h,[]):
                if p^g.p[e]==wanted:
                    c=score+g.w[e]
                    if best is None or c<best:best=c
            vals.append((f,support(f^x),h))
        trace.append((step,len(S),None if best is None else (best>>g.m,list(bits(g.matching(best))))))
        if step==g.N:break
        new=S.copy()
        def offer(f):
            seen=0
            for e in bits(f):
                if seen&g.mask[e]:return
                seen|=g.mask[e]
            h=g.U^seen
            if len(list(bits(h)))!=2:return
            key=h,g.parity(f)
            v=g.cost(f)
            if key not in new or v<new[key]:new[key]=v
        for (a,sa,ha),(b,sb,hb) in combinations(vals,2):
            if not sa&sb:
                f=a^b^x
                for u,v in combinations(bits(ha|hb),2):
                    for e in by_end.get(1<<u|1<<v,[]):offer(f|1<<e)
            for c in comps(a^b):
                offer(a^c)
                offer(b^c)
        if new==S:break
        S=new
    print('synchronous rounds',trace)
    assert best==opt[wanted]
    return trace


if __name__=='__main__':
    for name in ['lock','trap','overlap','noleaf']:
        print(name)
        g=example(name)
        print('graph order and size',g.N,g.m)
        roots=independent(g,name=='trap')
        if name=='lock':assert roots==[[1,2]]*3
        if name=='trap':assert roots==[[0,1,2,6]]*3
        if name=='overlap':assert roots==[[0,1,2,6]]*2+[[0,1,2,4,5,6]]
        if name=='noleaf':
            P=sum(1<<i for i in [3,4,5,6,7,8,9])
            Q=sum(1<<i for i in [10,11,12,13,14,16,20])
            C=sum(1<<i for i in [3,4,5,6,7,10,11,12,13,14])
            for F in (P,Q):
                V=sum(g.mask[i] for i in bits(F))
                assert g.cost(F)==min(x for x in g.opts(V) if x is not None)
            assert P^Q==C^(1<<8)^(1<<9)^(1<<16)^(1<<20)
            assert P^C^1<<15==g.matching(g.opts(g.U)[1])
        section3(g)

    print('parallel two-cycle and integer ties')
    v=-(1<<400)
    g=Graph(2,[(0,1,v,1),(0,1,v,0),(0,1,v,1),(0,1,v+1,0)])
    assert independent(g)==[[0]]*3
    assert section3(g)[0][-1]==(v,[1])
    print('one parity only')
    assert section3(Graph(4,[(0,1,-5,1),(2,3,20,1),(1,2,1,0),(3,0,20,0)]))[-1][-1] is None
    print('impossible')
    assert section3(Graph(4,[(0,1,-6,1)]))==[]
