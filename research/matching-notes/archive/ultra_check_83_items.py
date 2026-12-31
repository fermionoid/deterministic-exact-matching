"""Independent checks of sections 2-4. Python 3.11, integer arithmetic."""
from collections import Counter,defaultdict
from itertools import combinations,combinations_with_replacement,product
from math import comb
from random import Random


def scalar(a,b):
    return sum(x*y for x,y in zip(a,b))


def basis(h,seed):
    D=4**h
    U=list(range(D))
    if seed:
        Random(seed).shuffle(U)
    low=[a for a in range(D) if a.bit_count()<=h]
    high=[b for b in range(D) if b.bit_count()>h]
    f=[[int((a&u)==a) for u in U] for a in low]
    chars=[[(-1)**((b&u).bit_count()) for u in U] for b in high]
    V=D*(1+len(low))
    generators=[]
    for i,a in enumerate(low):
        for p,u in enumerate(U):
            g=[0]*V
            g[p]=f[i][p]
            g[D*(i+1)+p]=1
            g[D*(i+1)+(p+1)%D]=-1
            generators.append(g)
    normals=[]
    for char in chars:
        v=char[:]
        for row in f:
            b=0
            for x,s in zip(row,char):
                v.append(b)
                b+=x*s
            assert b==0
        normals.append(v)
    for j in range(len(low)):
        normals.append([int(i//D==j+1) for i in range(V)])
    assert all(scalar(a,b)==0 for a in generators for b in normals)
    assert all(abs(x)<=D for b in normals for x in b)
    return U,low,chars,generators,normals


def rank(rows,mod=1000003):
    pivots={}
    for v in rows:
        a=v.copy()
        for j in range(len(a)):
            if a[j]%mod==0:continue
            if j in pivots:
                u=pivots[j]
                c=a[j]
                for k in range(j,len(a)):
                    a[k]=(a[k]-c*u[k])%mod
            else:
                c=pow(a[j],-1,mod)
                pivots[j]=[(c*x)%mod for x in a]
                break
    return len(pivots)


def integer_shell(d,k):
    # All vectors with l1 exactly k, including repeated units.
    for m in range(1,min(d,k)+1):
        for cuts in combinations(range(1,k),m-1):
            r=(0,)+cuts+(k,)
            sizes=[b-a for a,b in zip(r,r[1:])]
            for signed in product((-1,1),repeat=m):
                vals=[a*b for a,b in zip(sizes,signed)]
                for points in combinations(range(d),m):
                    yield tuple(zip(points,vals))


def shortest(U,chars,h):
    for k in range(1,2**h+1):
        solutions=[]
        tested=0
        for sparse in integer_shell(len(U),k):
            tested+=1
            if any(sum(b[i]*v for i,v in sparse) for b in chars):continue
            # Independent integral Mobius reconstruction on the Boolean cube.
            a=[0]*len(U)
            for i,v in sparse:a[U[i]]=v
            for j in range(2*h):
                for p in range(len(U)):
                    if p>>j&1:a[p]-=a[p^(1<<j)]
            assert all(v==0 for i,v in enumerate(a) if i.bit_count()>h)
            assert all(sum(v for i,v in enumerate(a) if i&p==i)==dict(sparse).get(j,0)
                       for j,p in enumerate(U))
            solutions.append(sparse)
        print("shell h, norm, tested, solutions",h,k,tested,len(solutions))
        assert bool(solutions)==(k==2**h)
    return set(solutions)


def pairings(V):
    if not V:
        yield ()
    else:
        i=V[0]
        for j in V[1:]:
            for M in pairings([u for u in V[1:] if u!=j]):
                yield ((i,j),)+M


def test_pairs(h,U,known=None):
    index={u:i for i,u in enumerate(U)}
    supports=set()
    for M in pairings(list(range(2*h))):
        sparse=[]
        for picks in product((0,1),repeat=h):
            u=sum(1<<e[t] for e,t in zip(M,picks))
            sparse.append((index[u],(-1)**sum(picks)))
        S=tuple(sorted(sparse))
        if known is not None:assert S in known
        support=tuple(i for i,v in S)
        assert len(set(support))==2**h and support not in supports
        supports.add(support)
    print("pairing supports",h,len(supports))


def certified_h2(normals):
    """Finite certificate for EVERY d of weight <=12, in lexicographic cube order.
    No appeal to random sampling. All numbers are coefficients of the
    displayed normal vectors or of the item pair sums, before the 20C shift.
    """
    V=192
    M=1153**6
    alpha=(4,7,16,109,391)
    R=[1216-s for s in (0,1,4,13,32,71,124,218,375,572,744)]
    # Rule out short integer relations among the eleven long row constants.
    sums=[]
    for k in range(7):
        values=[sum(s) for s in combinations_with_replacement(R,k)]
        if k<=3:assert len(set(values))==len(values)
        sums.append(set(values))
        for j in range(k):
            if j+k<=6:assert sums[j].isdisjoint(sums[k])
    # Possible projections after enforcing zero sum in each long row.
    cols=list(zip(*normals[:5]))
    assert len(cols)==V and max(abs(scalar(alpha,x)) for x in cols)==527
    options=set(cols[:16])
    pairs=set()
    for j in range(1,12):
        for a,b in combinations(cols[16*j:16*j+16],2):
            pairs.add(tuple(x-y for x,y in zip(a,b)))
    for T in (options,pairs):T.update([tuple(-u for u in v) for v in T])
    zero=(0,)*5
    layers=[{zero}]+[set() for i in range(6)]
    for i in range(1,7):
        for cost,choices in ((1,options),(2,pairs)):
            if cost>i:continue
            for x in layers[i-cost]:
                layers[i].update(tuple(a+b for a,b in zip(x,y)) for y in choices)
    allwords=set.union(*layers)
    assert len(allwords)==32731
    assert all(scalar(alpha,x)!=0 for x in allwords if x!=zero)
    print("h=2 projected layers",list(map(len,layers)),"union",len(allwords))
    c=[M*t for t in alpha]+[M*3163*v for v in R]
    P=[20000000*M+sum(pow(i,j,193)*1153**(j-1) for j in range(1,7))
       for i in range(V)]
    raw=[P[i]+scalar(c,vals) for i,vals in enumerate(zip(*normals))]+P
    assert min(raw)>5*(max(raw)-min(raw))
    assert all(20000000*M<=z<20000001*M for z in P)
    assert all(193%j for j in range(2,14)) and 6*192<1153
    return c,P


def potentials(h,gens,normals):
    V=len(gens[0])
    q=2*V
    sparse_count=sum(comb(q,i)*2**i for i in range(1,13))
    if h==1:
        # Full sparse avoidance by radix. Modulo 3**V read each pair sum;
        # after division each normal dot product has magnitude <=12.
        assert max(abs(a) for row in normals for a in row)==1
        c=[3**V * 13**j for j in range(len(normals))]
        P=[3**i for i in range(V)]
    else:
        assert h==2
        c,P=certified_h2(normals)
    assert 0<=min(c+P)<=max(c+P)<=sparse_count
    f=[P[i]+scalar(c,vals) for i,vals in enumerate(zip(*normals))]+P
    C=max(1,max(map(abs,f)))
    return [v+20*C for v in f],19*C


def all_keys(h,gens,normals):
    V=len(gens[0])
    weights,B=potentials(h,gens,normals)
    T=1+12*B+sum(weights)
    need=defaultdict(list)
    keys=[]
    for g in gens:
        doubled=g+[-x for x in g]
        pos=tuple(i for i,v in enumerate(doubled) if v>0)
        neg=tuple(i for i,v in enumerate(doubled) if v<0)
        s=sum(weights[i] for i in pos)
        assert s==sum(weights[i] for i in neg) and s<6*B
        keys.append(T-s)
        need[s].append((pos,neg))
    assert sum(weights)<T<sum(sorted(keys)[:2])
    S=2*max(2,max(weights+keys))
    heavy=4*(4**h)*S
    got=defaultdict(list)
    # Enumerate all actual binary item choices of size up to 5, pruning
    # cardinalities whose lightest/heaviest possible sums are out of range.
    counts=[]
    for k in range(6):
        if not sum(sorted(weights)[:k])<=max(need):continue
        if not sum(sorted(weights,reverse=True)[:k])>=min(need):continue
        counts.append(k)
        if k==3:
            for i,a in enumerate(weights):
                for j in range(i+1,len(weights)):
                    b=a+weights[j]
                    for l in range(j+1,len(weights)):
                        s=b+weights[l]
                        if s in need:got[s].append((i,j,l))
        else:
            for A in combinations(range(len(weights)),k):
                s=sum(weights[i] for i in A)
                if s in need:got[s].append(A)
    for s,P in need.items():
        for pos,neg in P:
            assert sorted(got[s])==sorted((pos,neg)),(h,s,got[s])
    print("h, q, keys, searched k, exact solutions, S, shortest",
          h,len(weights),len(keys),counts,sum(len(v)*len(got[s]) for s,v in need.items()),
          S,2*S*2**h)
    assert heavy>2*S*(2**h)


def main():
    for h in (1,2):
        U,low,chars,G,Q=basis(h,0)
        assert rank(G)==len(G) and rank(Q)==len(Q)==4**h
        assert len(G)+len(Q)==len(G[0])
        short=shortest(U,chars,h)
        test_pairs(h,U,short)
        all_keys(h,G,Q)
        for seed in (37,83):
            U2,_,_,G2,Q2=basis(h,seed)
            assert rank(G2)==len(G2) and rank(Q2)==len(Q2)
        if h==2:
            mid=[(a+b)//2 for a,b in zip(Q[0],Q[1])]
            assert [2*v for v in mid]==[a+b for a,b in zip(Q[0],Q[1])]
            assert all(scalar(mid,g)==0 for g in G)
            print("integer half sum of two independent extended chars verified")
    for h in range(3,7):
        test_pairs(h,list(range(4**h)))


if __name__=="__main__":
    main()

