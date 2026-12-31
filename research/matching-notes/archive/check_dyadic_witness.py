"""Cross-check polynomial-time high-rank recovery and unrestricted parity."""
from random import Random
from collections import Counter
from dyadic_witness import high_graph, high_witness, parity_count
from dyadic_joins import bits

def score(edges,x):
    t=w=0
    for i in bits(x):
        u,v,a=edges[i]
        t^=(1<<u)^(1<<v)
        w+=a
    return t,w

def main():
    rnd=Random(12529)
    counts=Counter()
    for sample in range(900):
        n=rnd.randrange(1,9)
        edges=[(rnd.randrange(n),rnd.randrange(n),rnd.randrange(-19,20))
               for _ in range(rnd.randrange(14))]
        q=rnd.choice((4,4,8,8,16))
        T,w=score(edges,rnd.randrange(1<<len(edges)))
        if sample%4==1:
            T=rnd.randrange(1<<n)
        r=rnd.randrange(q)
        allowed=True
        try:
            a=high_graph(n,edges,T,r,q)
        except ValueError:
            a=None
            allowed=False
        num=small=0
        for x in range(1<<len(edges)):
            t,w=score(edges,x)
            if t==T and w%q==r:
                num+=1
                if a is not None and x & ~a == 0:
                    small+=1
        if not allowed:
            assert num==0
            counts["inconsistent"]+=1
        if a is not None:
            assert small%2==1
            z=high_witness(n,edges,T,r,q)
            t,w=score(edges,z)
            assert t==T and w%q==r
            counts["success"]+=1
            if num%2==0:
                counts["full_even"]+=1
        assert num%2==parity_count(n,edges,T,r,q)
        counts["parity"]+=1
    print(counts,flush=True)
    # The full family has even size; one representative per vertex suffices.
    n=15
    e=[(u,u,1) for u in range(n) for _ in range(2)]
    ans=high_witness(n,e,0,11,16)
    assert ans.bit_count()==11 and not parity_count(n,e,0,11,16)
    print("loops",len(e),ans.bit_count())
    # A nontrivial simple graph.
    e=[(u,v,1) for u in range(10) for v in range(u)]
    ans=high_witness(10,e,0,13,16)
    assert ans.bit_count()%16==13
    print("K10",len(e),ans.bit_count())

if __name__=='__main__':
    main()
