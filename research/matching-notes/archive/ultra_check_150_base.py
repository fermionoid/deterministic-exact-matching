"""Full repeats of the two old traps; independent check of threshold and base."""
import odd_joins as o
from fractions import Fraction
from collections import Counter
from random import Random

def old(extra):
    E=[]
    for i in range(31):
        E.extend([(i,i+31,1),(i+31,i+62,1),(i+62,i,1)])
    E.extend((i,(i+1)%93,1) for i in range(93))
    E.extend([(93,94,1)]*extra)
    n=93+2*bool(extra)
    stats={}
    x=o.solve(n,E,0,1,9,3,stats)
    assert stats['pack']==1 and x is not None and 0<=x<1<<len(E)
    parity=weight=0
    for j,(a,b,c) in enumerate(E):
        if x>>j&1:
            weight+=c
            parity^=(1<<a)^(1<<b)
    assert parity==0 and weight%9==1
    print('old',n,len(E),stats,weight,x,flush=True)

def small():
    # Eight nonoverlapping four-cycles with even cut parities. Each individual
    # success probability is 1/4. E=1 is insufficient for want=2, E=5/4 works.
    def record(base,expected):
        m=8
        M=[15<<(4*i) for i in range(m)]
        B=[u<<(4*i) for i in range(m) for u in (3,5,9)]
        d=[]
        calc=o.unit_probability
        def watch(mask,z,basis,cost,p):
            if len(basis)==len(B):d.append(mask)
            return calc(mask,z,basis,cost,p)
        try:
            o.unit_probability=watch
            x=o.good_base(M,base,B,(1<<(4*m))-1,(1,)*(4*m),3)
        finally:o.unit_probability=calc
        assert len(d)==expected and sum((x&f).bit_count()!=2 for f in M)>=2
        assert all(((x^base)&f).bit_count()%2==0 for f in M)
        print('prefix size',len(d))
    record(0,0)
    record(sum(3<<(4*i) for i in range(8)),5)
    rnd=Random(150)
    cnt=Counter()
    for i in range(300):
        k=rnd.randrange(1,6)
        B=[1<<j for j in range(k)]
        # independent characters, arbitrary overlap of dependence among cycles
        cols=rnd.sample(range(1,1<<k),rnd.randint(1,min(12,(1<<k)-1)))
        B=[sum(((v>>j)&1)<<u for u,v in enumerate(cols)) for j in range(k)]
        S=[0]
        for b in B:
            S+=[x^b for x in S]
        S=set(S)
        off=rnd.randrange(1<<len(cols))
        M=[];j=0
        while j<len(cols):
            a=min(rnd.randrange(1,5),len(cols)-j)
            M.append(((1<<a)-1)<<j)
            j+=a
        p=rnd.choice((3,5,7))
        W=[rnd.randrange(1,p) for _ in cols]
        def ok(m,x):
            return sum((-w if x>>i&1 else w) for i,w in enumerate(W) if m>>i&1)%p!=0
        probs=[Fraction(sum(ok(m,x^off) for x in S),len(S)) for m in M]
        if sum(probs)<=((len(M)+3)//4-1):continue
        x=o.good_base(M,off,B,(1<<len(cols))-1,W,p)
        assert x^off in S and sum(ok(m,x) for m in M)*4>=len(M)
        cnt['passed']+=1
    print(cnt)
if __name__=='__main__':
    old(0)
    old(1699)
    small()
