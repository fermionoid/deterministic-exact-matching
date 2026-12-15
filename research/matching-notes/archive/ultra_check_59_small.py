"""Exact comparison of all matchings with the baseline. No external dependencies."""
from itertools import combinations,product
from collections import Counter

def matchings(n,weights):
    def rec(S):
        if not S:
            yield (0,0)
            return
        a=min(S)
        for b in sorted(S-{a}):
            if (a,b) in weights:
                for mask,w in rec(S-{a,b}):
                    yield mask|(1<<(a//2) if a//2==b//2 else 0),w+weights[a,b]
    return list(rec(set(range(2*n))))
def hit(B,n):
    return min(i.bit_count() for i in range(1<<n) if all(i&x for x in B))
def block(signs):
    n=3*len(signs)
    A={(2*i,2*i+1):0 for i in range(n)}
    for j,sign in enumerate(signs):
        for side in range(2):
            for a,b in combinations(range(3),2):
                A[6*j+2*a+side,6*j+2*b+side]=sign*(1-side)
    L=matchings(n,A)
    t=hit({((1<<n)-1)^z for z,w in L if w<0},n)
    u=hit({((1<<n)-1)^z for z,w in L if w!=0},n)
    print('blocks',signs,'distribution',sorted(Counter(w for _,w in L).items()),'tau',t,u)
    assert t==2*signs.count(-1) and u==2*len(signs)
def all6(alphabet):
    # Fixed zero M. Every other edge absent or has one of the non-None costs.
    n=3
    F={(2*i,2*i+1):0 for i in range(n)}
    E=[e for e in combinations(range(2*n),2) if e not in F]
    # Powers of two give each possible perfect matching a nonbaseline edge mask.
    A={**F,**{e:1<<i for i,e in enumerate(E)}}
    P=[(7^z,[i for i in range(len(E)) if w>>i&1]) for z,w in matchings(n,A) if w]
    hits=[hit([x for x in range(8) if b>>x&1 and x],3) for b in range(256)]
    maxima=Counter()
    tested=0
    for case in product(alphabet,repeat=len(E)):
        a=b=0;values=set();neg=set()
        for mask,J in P:
            w=0
            for j in J:
                if case[j] is None:break
                w+=case[j]
            else:
                if w!=0:
                    b|=1<<mask;values.add(w)
                    if w<0:a|=1<<mask;neg.add(w)
        assert hits[a]<=2*len(neg) and hits[b]<=2*len(values)
        if min(neg,default=0)>=-1:maxima['one']=max(maxima['one'],hits[a])
        if all(abs(v)==1 for v in values):maxima['both']=max(maxima['both'],hits[b])
        tested+=1
    print('six vertices',alphabet,tested,'D=1 maxima',dict(maxima))
if __name__=='__main__':
    for signs in [(-1,),(-1,-1),(-1,1),(-1,-1,1,1)]:block(signs)
    all6((None,-1,0))
    all6((None,-1,1))

