"""Round 274. Exact checks of (2), (3) without numerical complex arithmetic."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from random import Random


class Z:
    # a + b*u,  u^2 = c*u-1.  For q=2 use -1 in Q(i).
    c = 0

    def __init__(self,a=0,b=0):
        self.a,self.b = Q(a), Q(b)

    def __bool__(self):
        return bool(self.a or self.b)

    def __eq__(self,o):
        if not isinstance(o,Z):
            o = Z(o)
        return self.a == o.a and self.b == o.b

    def __add__(self,o):
        if not isinstance(o,Z):
            o = Z(o)
        return Z(self.a+o.a,self.b+o.b)

    __radd__ = __add__

    def __neg__(self):
        return Z(-self.a,-self.b)

    def __sub__(self,o):
        return self + (-o)

    def __mul__(self,o):
        if not isinstance(o,Z):
            o = Z(o)
        a,b,t,s = self.a,self.b,o.a,o.b
        return Z(a*t-b*s,a*s+b*t+self.c*b*s)

    __rmul__ = __mul__

    def inv(self):
        d = self.a**2+self.c*self.a*self.b+self.b**2
        return Z((self.a+self.c*self.b)/d,-self.b/d)


def negative_inverse(A):
    n = len(A)
    M = [row + [Z(-int(i==j)) for j in range(n)] for i,row in enumerate(A)]
    for j in range(n):
        p = next(i for i in range(j,n) if M[i][j])
        M[p],M[j] = M[j],M[p]
        b = M[j][j].inv()
        M[j] = [v*b for v in M[j]]
        for i in range(n):
            if i != j and M[i][j]:
                M[i] = [v-M[i][j]*u for v,u in zip(M[i],M[j])]
    return [row[n:] for row in M]


def pf(A):
    @lru_cache(None)
    def calc(I):
        if not I:
            return 1
        return sum((-1)**(j+1)*A[I[0]][I[j]]*calc(I[1:j]+I[j+1:])
                   for j in range(1,len(I)) if A[I[0]][I[j]])
    return calc


def check_identity(q,m,dense=False):
    Z.c = {2:0,3:-1,4:0,6:1}[q]
    u = Z(-1) if q==2 else Z(0,1)
    roots = [Z(1)]
    for _ in range(q-1):
        roots.append(roots[-1]*u)
    assert all(v!=1 for v in roots[1:]) and roots[-1]*u == 1
    n = 2*m
    ref = [37,41,43,47,53,59][:m]
    edges = [(2*i,2*i+1,a,0) for i,a in enumerate(ref)]
    for i,j in combinations(range(n),2):
        if dense:
            if i//2==j//2:
                continue
            wt = 1
        else:
            if i>=2 and (j%2 or i//2==j//2):
                continue
            wt = int(i==0)
        for k in range(1+int((i+j)%3 == 0)):
            edges.append((i,j,1+(i+2*j+k)%3,wt+q*(2*i-5*j+k)))
    inc = [[] for _ in range(n)]
    for i,j,x,w in edges:
        inc[i].append((j,w))

    def matches(I,tot=0):
        if not I:
            yield tot%q
            return
        i=min(I)
        for j,w in inc[i]:
            if j in I:
                yield from matches(I-{i,j},tot+w)

    spectrum=list(matches(set(range(n))))
    assert spectrum.count(0)==1
    B=[]
    scale=1
    for a in ref:
        scale*=a
    for phase in range(q):
        A=[[Z() for _ in range(n)] for _ in range(n)]
        for i,j,x,w in edges:
            A[i][j]+=roots[(phase*w)%q]*x
            A[j][i]=-A[i][j]
        R=negative_inverse(A)
        assert all(R[i][j]==-R[j][i] for i in range(n) for j in range(n))
        P=pf(A)
        B.append((P(tuple(range(n))),P,pf(R)))
    for mask in range(1<<m):
        I=tuple(i for i in range(n) if (mask>>(i//2))&1)
        J=tuple(i for i in range(n) if i not in I)
        denom=1
        for j in I[::2]:
            denom*=ref[j//2]
        assert all(b*R(I)==P(J) for b,P,R in B)
        assert sum(b*R(I) for b,P,R in B)*denom == q*scale
    print('q, m, dense, PM, subsets',q,m,dense,len(spectrum),1<<m)


def det(H):
    return H[0][0]*H[1][1]-H[0][1]*H[1][0]


def rectangle():
    rng = Random(274)
    nonzero=0
    for _ in range(200):
        A=[[0]*8 for _ in range(8)]
        for i,j in combinations(range(8),2):
            A[i][j]=rng.randint(-5,5)
            A[j][i]=-A[i][j]
        blocks=[[[rng.randint(-3,3) for j in range(2)] for i in range(2)]
                for e in range(4)]
        # Directions indexed (left0,right0), (left1,right0),
        # (left0,right1), (left1,right1). Mixed difference is exact at degree 4.
        formal=0
        for mask in range(16):
            M=[r[:] for r in A]
            for e,T in enumerate(blocks):
                if (mask>>e)&1:
                    for i,j in ((0,0),(0,1),(1,0),(1,1)):
                        a,b=2*(e%2)+i,4+2*(e//2)+j
                        M[a][b]+=T[i][j]
                        M[b][a]-=T[i][j]
            formal+=(-1)**mask.bit_count()*pf(M)(tuple(range(8)))
        S,T=([[u[0]*v[1]-u[1]*v[0] for v in blocks[e+1]]
              for u in blocks[e]] for e in (0,2))
        polar=det([[S[i][j]+T[i][j] for j in range(2)] for i in range(2)])-det(S)-det(T)
        assert formal==-polar
        nonzero+=bool(polar)
    print('rectangle cases, nonzero',200,nonzero)


if __name__ == '__main__':
    for q in (2,3,4,6):
        check_identity(q,5)
    check_identity(6,5,True)
    rectangle()

