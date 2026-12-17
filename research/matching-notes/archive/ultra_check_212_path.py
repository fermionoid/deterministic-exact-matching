"""Independent small tests of the interval identity, affine hull and grouped flips."""
from collections import defaultdict
from itertools import combinations,combinations_with_replacement
def match(V):
    if not V:yield [];return
    for j in range(1,len(V)):
        for rest in match(V[1:j]+V[j+1:]):
            yield [(V[0],V[j])]+rest

def aff(F):
    if not F:return False
    W={x^F[0] for x in F}
    return all(u^v in W for u in W for v in W)

def check(m):
    n=2*m
    words=triples=affs=expanded=0
    for D in match(tuple(range(n))):
        words+=1
        path=[((1<<b)-(1<<a)) for a,b in D]
        odd=[u if u.bit_count()%2 else u^((1<<(n+1))-1) for u in path]
        deficit={}
        tight={}
        layers=defaultdict(list)
        for x in range(1<<m):
            y=z=0;mt=[None]*n
            for i,(a,b) in enumerate(D):
                if x>>i&1:y^=path[i];z^=odd[i]
                else:mt[a]=mt[b]=i
            w=x.bit_count()
            delta=y.bit_count()-w
            deficit[x]=delta
            assert delta==(y&(y<<1)).bit_count()
            assert z.bit_count()-w==(z&(((z<<1)&((1<<(n+1))-1))|(z>>n))).bit_count()
            assert (z.bit_count()-w)%2==0
            assert (not delta)==(z.bit_count()==w)
            if delta:continue
            for j in range(n-1):
                if y>>j&1:
                    assert mt[j] is None and mt[j+1] is None
                    mt[j]=mt[j+1]=m+j
            assert None not in mt
            tight[x]=tuple(mt)
            layers[w].append(x)
        for a,b,c in combinations_with_replacement(tight,3):
            triples+=1
            assert deficit[a^b^c]==sum(len(set(z))==3 for z in zip(tight[a],tight[b],tight[c]))
        for w,G in layers.items():
            for k in range(m+1):
                if (1<<k)>len(G):break
                for F in combinations(G,1<<k):
                    if not aff(F):continue
                    affs+=1
                    # Use the actual phase truth tables on the space as the grouping key.
                    groups=defaultdict(int)
                    for i in range(m):
                        col=tuple((x^F[0])>>i&1 for x in F)
                        if any(col):groups[col]|=1<<i
                    assert len(groups)>=k
                    if len(groups)>k:expanded+=1
                    hull={F[0]}
                    for mask in groups.values():hull|={x^mask for x in hull}
                    assert set(F)<=hull<=set(G)
                    touched=set()
                    for mask in groups.values():
                        changed={i for i in range(n) if tight[F[0]][i]!=tight[F[0]^mask][i]}
                        assert touched.isdisjoint(changed)
                        touched.update(changed)
    print('m,words,triples,spaces,expanded',m,words,triples,affs,expanded)
if __name__=='__main__':
    for m in range(1,6):check(m)
