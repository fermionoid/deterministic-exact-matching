"""Exact low-order audit. Integer row operations and full odd-cut face closure."""
from collections import Counter
from functools import reduce
from itertools import combinations,product
from operator import or_
from random import Random
from math import gcd

def mask(places):return sum(1<<i for i in places)
def bits(v):
    while v:
        yield (v&-v).bit_length()-1
        v&=v-1
def union(V):return reduce(or_,V,0)
def vector(v,m):return [v>>i&1 for i in range(m)]
def matchings(n,E):
    D=[[] for _ in range(n)]
    for i,(x,y) in enumerate(E):
        D[x].append((y,i))
        D[y].append((x,i))
    def rec(U):
        if not U:
            yield 0
            return
        x=next(bits(U))
        for y,i in D[x]:
            if U>>y&1:
                for r in rec(U^(1<<x)^(1<<y)):
                    yield r|(1<<i)
    return tuple(sorted(rec((1<<n)-1)))

def lattice(rows):
    # Each Euclidean update is unimodular. Pivot rows need no back reduction.
    piv={}
    for V in rows:
        row=V.copy()
        for i in range(len(row)):
            if not row[i]:continue
            if i not in piv:
                piv[i]=row if row[i]>0 else [-x for x in row]
                break
            while row[i]:
                a=piv[i]
                q=a[i]//row[i]
                piv[i],row=row,[u-q*v for u,v in zip(a,row)]
            if piv[i][i]<0:piv[i]=[-x for x in piv[i]]
    return piv
def inside(piv,V):
    a=V.copy()
    for i in range(len(a)):
        if not a[i]:continue
        if i not in piv or a[i]%piv[i][i]:return False
        q=a[i]//piv[i][i]
        a=[x-q*y for x,y in zip(a,piv[i])]
    return not any(a)

def petersen():
    return [(i,(i+1)%5) for i in range(5)]+[(i+5,5+(i+2)%5) for i in range(5)]+[(i,5+i) for i in range(5)]
def splice(E,a,G,b,order=(0,1,2)):
    L=[(x,y) for x,y in E if a not in (x,y)]
    R=[(x,y) for x,y in G if b not in (x,y)]
    X=[x+y-a for x,y in E if a in (x,y)]
    Y=[x+y-b for x,y in G if b in (x,y)]
    assert len(X)==len(Y)==len(order)==3
    n=1+max(max(e) for e in E)
    out=L+[(n+x,n+y) for x,y in R]+[(X[i],n+Y[j]) for i,j in enumerate(order)]
    rel={v:i for i,v in enumerate(sorted({x for e in out for x in e}))}
    return [(rel[x],rel[y]) for x,y in out]
def expand(E,v):
    n=max(max(e) for e in E)+1
    t=iter([v,n,n+1])
    G=[tuple(next(t) if x==v else x for x in e) for e in E]
    return G+[(v,n),(n,n+1),(v,n+1)]

def coexists(n,E,S):
    seen=1
    for _ in range(n):
        for x,y in E:
            if (seen>>x|seen>>y)&1:seen|=(1<<x)|(1<<y)
    return seen==(1<<n)-1 and union(S)==(1<<len(E))-1

class Instance:
    def __init__(self,E):
        self.E=E
        n=self.n=max(max(e) for e in E)+1
        m=self.m=len(E)
        self.P=P=matchings(n,E)
        self.ok=coexists(n,E,P)
        if not self.ok:return
        self.V={p:vector(p,m)+[1] for p in P}
        D=[0]*n
        for i,(x,y) in enumerate(E):D[x]|=1<<i;D[y]|=1<<i
        self.D=D
        self.sh={}
        self.tight={}
        # Only cuts having full edge coverage by single-crossing matchings can be tight.
        def scan(i,C,S,k):
            if i==n:
                if 3<=k<=n-3 and k%2:
                    T=frozenset(p for p in P if (p&C).bit_count()==1)
                    if union(T)==(1<<m)-1:
                        self.sh[S]=C
                        self.tight[S]=T
                return
            scan(i+1,C,S,k)
            scan(i+1,C^D[i],S|(1<<i),k+1)
        scan(1,0,0,0)
        self.faces={frozenset(P)}
        for T in set(self.tight.values()):
            self.faces.update({T&J for J in self.faces if union(T&J)==(1<<m)-1})
        self.Q={F:frozenset(s for s in self.tight if F<=self.tight[s]) for F in self.faces}
        self.above={F:[H for H in self.faces if F<H] for F in self.faces}
        self.cover={F:[H for H in A if not any(B<H for B in A)] for F,A in self.above.items()}
        self.jump={}
        for F in self.faces:
            for H in self.cover[F]:
                vals={tuple(self.s(M,S) for M in sorted(H-F)) for S in self.Q[F]-self.Q[H]}
                assert len(vals)==1
                self.jump[F,H]=min(vals.pop())
                assert self.jump[F,H] in (1,2)
    def s(self,M,A):
        return (M&self.sh[A]).bit_count()//2
    def table(self,F,stats):
        Q=self.Q
        groups=[set(F)]
        first=set(F)
        for H in self.cover[F]:
            diff=Q[F]-Q[H]
            step=self.jump[F,H]
            rows={p for p in H if all(self.s(p,C)==step for C in diff)}
            assert rows
            first.update(rows)
            groups.append(rows)
            if step!=2:continue
            stats['double_covers']+=1
            for G in self.cover[H]:
                stats['second_layers']+=1
                diff2=Q[H]-Q[G]
                for t in (0,1):
                    # A stricter test: intersect valid rows across all choices of C,B.
                    rows={p for p in G if all(self.s(p,C)==t for C in diff)
                          and all(self.s(p,B)==1 for B in diff2)}
                    if rows:stats['nonempty_'+str(t)]+=1
                    groups.append(rows)
        rows=set()
        for R in groups:
            # Every group is constant in ALL tight coordinates of F.
            assert len({tuple(self.s(p,S) for S in Q[F]) for p in R})<=1
            rows.update(R)
        return first,rows
    def test(self,stats):
        stats['graphs']+=1
        stats['matchings']+=len(self.P)
        for F in self.faces:
            stats['faces']+=1
            first,rows=self.table(F,stats)
            V={p:tuple(self.s(p,S) for S in self.Q[F]) for p in self.P}
            basecache={}
            firstcache={}
            for p in self.P:
                stats['targets']+=1
                if p in first:continue
                upper=V[p]
                if upper not in basecache:
                    pts={u for u in rows if all(a<=b for a,b in zip(V[u],upper))}
                    basecache[upper]=lattice(self.V[u] for u in sorted(pts))
                    firstcache[upper]=lattice(self.V[u] for u in sorted(pts&first))
                if not inside(firstcache[upper],self.V[p]):
                    stats['first_fails_dominance']+=1
                if p in rows:continue
                assert inside(basecache[upper],self.V[p]),(self.E,F,p,upper)
                stats['nonlisted_generated']+=1

def example():
    X=expand(petersen(),0)
    # IDs 0 and 4 meet 0,10. The old edge 10 now meets 11.
    assert X[:5]==[(0,1),(1,2),(2,3),(3,4),(4,10)]
    I=Instance(X)
    a=mask([0,4,10])
    b=mask([0,4,10,11,12,13,14,15])
    for cost in [a,b]:
        val=lambda p:(p&cost).bit_count()
        F=frozenset(p for p in I.P if val(p)==min(map(val,I.P)))
        fr,R=I.table(F,Counter())
        print('budget 12',tuple(bits(cost)), 'first',len(fr),'all',len(R),'added',[tuple(bits(p)) for p in R-fr])
        assert R==set(I.P)
        for t in range(max(map(val,I.P))+1):
            piv=lattice(I.V[p] for p in R if val(p)<=t)
            assert all(inside(piv,I.V[p]) for p in I.P if val(p)<=t)
        if cost==b:
            assert len(fr)==7
            assert all(not inside(lattice(I.V[x] for x in fr),I.V[y]) for y in R-fr)
        else:
            assert len(fr)==8

def cases():
    P=petersen()
    yield P
    yield P+[P[0],P[8]]
    yield expand(P,0)
    yield expand(P,0)+[(0,1),(5,7)]
    for k in (1,2,5):
        yield expand(expand(P,0),k)
    yield expand(expand(expand(P,0),1),6)
    yield splice(P,0,P,0)
    yield splice(P,0,P,0,(1,2,0))
    yield expand(splice(P,0,P,0),0)
    # Join a Petersen pole to a cubic bipartite cube or a prism.
    cube=[(x,x^(1<<k)) for x in range(8) for k in range(3) if not x>>k&1]
    prism=[(3*i+j,3*i+(j+1)%3) for i in range(2) for j in range(3)]+[(j,j+3) for j in range(3)]
    yield splice(P,0,cube,0)
    yield splice(P,0,prism,0)
    yield [(0,1),(0,2),(1,2),(0,3),(0,4),(3,4),(5,6),(6,7),(7,5),(0,5),(1,6),(2,7),(3,6),(4,7)]
def main():
    example()
    s=Counter()
    for E in cases():
        I=Instance(E)
        assert I.ok
        I.test(s)
        print('n,m,p,faces,double',I.n,I.m,len(I.P),len(I.faces),list(I.jump.values()).count(2),flush=True)
    print('targeted',dict(s),flush=True)
    s.clear()
    pairs=list(combinations(range(6),2))
    masks={0}
    for p in matchings(6,pairs):
        masks.update({r|p for r in masks})
    for m in sorted(masks):
        if not m:continue
        I=Instance([pairs[i] for i in bits(m)])
        if I.ok:I.test(s)
    print('six',dict(s),flush=True)
    s.clear()
    rng=Random(448731)
    for n in (8,10,12):
        for j in range(120):
            E=set()
            for k in range(3+j%3):
                t=list(range(n));rng.shuffle(t)
                E.update(tuple(sorted(e)) for e in zip(t[::2],t[1::2]))
            I=Instance(sorted(E))
            if I.ok:I.test(s)
    print('sample',dict(s),flush=True)
if __name__=='__main__':main()
