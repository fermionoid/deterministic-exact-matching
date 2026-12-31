"""Test difference_cover on real matchings and exact square-free algebra over F2."""
from collections import defaultdict, Counter
from itertools import product, combinations
from random import Random

def bits(n):
    while n:
        i=n&-n;yield i
        n^=i

def subsets(n):
    i=n
    while True:
        yield i
        if not i:return
        i=(i-1)&n

def flip(Z,M):
    Z.symmetric_difference_update(subsets(M))

def monomials(terms):
    z=set()
    for term in terms:flip(z,term)
    return z

def mul(A,B):
    # square-zero quotient
    ans=set()
    for i in A:
        for j in B:
            if not i&j:ans.symmetric_difference_update((i|j,))
    return ans

def head(poly):
    def key(i):return i.bit_count(),-sum(x.bit_length() for x in bits(i))
    if not poly:return None
    j,l=min(map(key,poly))
    return j,-l,{i for i in poly if key(i)==(j,l)}

def pms(n,E):
    adj=[[] for i in range(n)]
    for j,(a,b,c) in enumerate(E):
        adj[a].append((b,1<<j));adj[b].append((a,1<<j))
    def rec(used,mask):
        if len(used)==n:yield mask;return
        a=next(i for i in range(n) if i not in used)
        for b,i in adj[a]:
            if b not in used:yield from rec(used|{a,b},mask|i)
    return set(rec(set(),0))

def cost(E,M):return sum(E[i.bit_length()-1][2] for i in bits(M))

def transformed(C,M):
    for i in C:
        p=1<<(i.bit_length()-1)
        if p&M:M^=i^p
    return M

def subst(C,f):
    # Expand the nonlinear substitution directly in the quotient.
    reps={1<<(c.bit_length()-1):set(subsets(c))-{0} for c in C}
    g=set()
    for i in f:
        a={i & ~sum(reps)}
        for p in bits(i&sum(reps)):a=mul(a,reps[p])
        g^=a
    return g

def check(n,E,C,rng,target,detail=False):
    m=len(E)
    feasible=pms(n,E)
    F={i for i in feasible if cost(E,i)==target}
    h=len(F)
    assert h or not detail
    D={a^b for a in F for b in F}
    P=sum(1<<(i.bit_length()-1) for i in C)
    union=sum(C)
    f=monomials(F)
    assert bool(f)==bool(h)
    g=monomials(transformed(C,M) for M in F)
    assert g==subst(C,f)
    assert f==subst(C,g)
    assert head(f)==head(g)
    cosets=defaultdict(set)
    for M in F:cosets[M&~union].add(M)
    result=set();modes=Counter();individual=[]
    for outside,G in cosets.items():
        ref=min(G)
        b=transformed(C,ref)&~P
        pivot={}
        lock=''
        for c in C:
            top=1<<(c.bit_length()-1)
            A=ref&c
            allowed=[A]
            if (ref^c) in feasible:
                allowed.append(c^A);lock+='F'
            else:lock+='p' if A else 'X'
            pivot[top]=[(int(bool(opt&top)),cost(E,opt),opt) for opt in allowed]
        modes[lock]+=1
        assert {transformed(C,M)&~P for M in G}=={b}
        via={outside+sum(z[2] for z in choices) for choices in product(*pivot.values())
             if cost(E,outside)+sum(z[1] for z in choices)==target}
        assert via==G
        truth=monomials(transformed(C,M) for M in G)
        individual.append(head(truth)[0])
        for order in [list(range(m)),list(range(m))[::-1],rng.sample(range(m),m)]:
            # Program state = accumulated cost, evaluate formally in F2.
            dp={cost(E,outside):{0}}
            for i in order:
                bit=1<<i
                nxt=defaultdict(set)
                opts=pivot.get(bit,[(int(bool(b&bit)),0,0)])
                for prior,Z in dp.items():
                    for selected,w,_ in opts:
                        q=nxt[prior+w]
                        q^=Z
                        if selected:
                            assert not any(u&bit for u in Z)
                            q.symmetric_difference_update(u|bit for u in Z)
                dp=nxt
            assert dp.get(target,set())==truth
        result^=truth
    assert result==g
    if detail:
        print("n m h |D| B, modes, local j, global (j,l,Q)",n,m,h,len(D),len(cosets),
              sorted(modes.items()),sorted(set(individual)),head(g))
    return bool(h)

def gadget():
    E=[];C=[]
    for base in (0,6):
        C.append(15<<len(E))
        E.extend((base+a,base+b,w) for a,b,w in
                 [(0,1,0),(1,2,0),(3,0,0),(2,3,0),(4,5,0),
                  (0,2,1),(0,2,1),(1,3,0),(0,4,1),(0,4,1),(1,5,0)])
    C.append(3<<len(E));E.extend([(12,13,0),(12,13,0)])
    pot=[-3,2,1]*4+[-2,2]
    return 14,[(a,b,w+pot[a]+pot[b]) for a,b,w in E],C

def main():
    rng=Random(213)
    n,E,C=gadget()
    check(n,E,C,rng,1,True)
    print('also check random orderings of physical edge IDs, negative costs, and empty layers')
    count=positive=0
    for i in range(60):
        perm=rng.sample(range(len(E)),len(E))
        F=[E[j] for j in perm]
        if i>=25:F=[(a,b,rng.randrange(-2,3)) for a,b,w in F]
        CC=[sum(1<<j for j,k in enumerate(perm) if (c>>k)&1) for c in C]
        target=1 if i<25 else rng.randrange(-4,5)
        positive+=check(n,F,CC,rng,target)
        count+=1
    print(count,positive)
if __name__=='__main__':main()
