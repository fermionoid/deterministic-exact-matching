"""Direct tests. No imports from the search program or reviewed material."""
from collections import Counter
from itertools import combinations,product
from functools import lru_cache,reduce
from operator import xor

def tree(A):
    edges=[(i,j) for (i,(a,b)),(j,(c,d)) in combinations(enumerate(A),2) if (a<c<b)!=(a<d<b)]
    S={0}
    for _ in A:
        S.update(i for i,j in edges if j in S)
        S.update(j for i,j in edges if i in S)
    return len(S)==len(A) and len(edges)==len(A)-1

def alternating(mask):
    V=[i for i in range(mask.bit_length()) if mask>>i&1]
    return all((x-y)%2 for x,y in zip(V,V[1:]+V[:1]))

def seven():
    A=[(0,2),(1,5),(3,13),(4,11),(6,10),(7,9),(8,12)]
    typ=[0,2,1,4,6,3,8,2,0,3,9,7,1,5]
    assert tree(A) and all((typ[a]^typ[b])==1 for a,b in A)
    exceptions=[]
    for i,j in combinations(range(7),2):
        a,b=A[i];c,d=A[j]
        for u,v in [(c,d),(d,c)]:
            B=A.copy()
            B[i]=tuple(sorted((a,u)))
            B[j]=tuple(sorted((b,v)))
            if tree(B):
                assert typ[a]//2!=typ[c]//2
                exceptions.append((i,j))
    V=[]
    full=(1<<14)-1
    for s in range(1,full+1):
        if not alternating(s):continue
        t=Counter(typ[i] for i in range(14) if s>>i&1)
        if all(t[k]==t[k^1]<=1 for k in range(10)):V.append(s)
    @lru_cache(None)
    def packs(s):
        return 1 if not s else sum(packs(s^m) for m in V if s&m==m and m&(s&-s))
    assert len(V)==17 and packs(full)==0
    chosen=[39,12297,2064,1248,294,519]
    supports=[[39,12297,1602,8460,2064,2064,1248,4992],
              [294,9807,12297,2064,2064,1248,4992],
              [519,12297,4866,8460,2064,2064,1248,1248]]
    assert reduce(xor,chosen)==full
    assert set(chosen)<=set(sum(supports,[]))<=set(V)
    for c in supports:
        assert all(sum(v>>i&1 for v in c)==2 for i in range(14))
    print('exception indices',exceptions,'valid masks',V,'partitions',packs(full))

def slots():
    E=[(i,(i+1)%8) for i in range(8)]+[(8,9),(1,5),(3,7),(0,8),(4,8),(2,9),(6,9)]
    P=[set(m) for m in combinations(range(len(E)),5) if len(set(u for j in m for u in E[j]))==10]
    assert len(P)==6
    assert all(not len(m&{9,11,14})%2 for m in P)
    assert all(len({x for e in m for x in E[e]})==4 for m in [{11,13},{12,14},{8,9},{8,10}])
    X,Z=[m for m in P if 8 in m]
    d2=[int(i in X)+int(i in Z) for i in range(len(E))]
    z2=[2*int(i>8)-int(i<8)-4*int(i==8) for i in range(len(E))]
    assert [sum(i in m for m in P if 8 not in m)-2*d2[i] for i in range(len(E))]==z2
    assert tree([(0,2),(4,6),(1,5),(3,7)]) and tree([(2,4),(0,6),(1,5),(3,7)])
    print('slot PMs',[sorted(m) for m in P],'2z',z2)

def reps():
    def cut(L):
        L=sorted(set(L))
        return L[:1]+[x for x in L if x[1]!=L[0][1]][:1]
    def plus(A,B):
        return [(w+v,(a+b)%3) for w,a in A for v,b in B]
    def val(L,t):
        return min((w for w,a in L if a!=t),default=None)
    def tables():
        return [[(w,i) for i,w in enumerate(S) if w is not None] for S in product([None,-1,0,1],repeat=3)]
    cnt=0
    for A,B in product(tables(),repeat=2):
        for op in [plus,lambda a,b:a+b]:
            L=op(A,B)
            R=cut(op(cut(A),cut(B)))
            for t in range(3):
                assert val(L,t)==val(R,t)
                cnt+=1
    print('Z/3 table tests',cnt)
if __name__=='__main__':
    seven()
    slots()
    reps()
