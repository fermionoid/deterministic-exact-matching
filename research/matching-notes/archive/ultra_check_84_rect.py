"""Round 84, independent exhaustive checks, Python 3.11 standard library."""
from itertools import permutations, product, combinations
from collections import Counter, defaultdict
from fractions import Fraction
from math import prod

# A mask has one bit per edge of the local 3 by 3 block.
perms=list(permutations(range(3)))
def sign(p):
    return (-1)**sum(a>b for i,a in enumerate(p) for b in p[i+1:])
def mask(p):
    return sum(1<<(3*i+j) for i,j in enumerate(p))
G=[mask(p) for p in perms]
s={mask(p):sign(p) for p in perms}
classes=[[v for v in G if s[v]==i] for i in (1,-1)]
def pair(x,y):
    return tuple(sorted((x,y)))
def D(x,y):
    # Two masks of bits occurring once / twice.
    return x^y,x&y
def value(x,M):
    return prod(x[i] for i in range(9) if M>>i&1)


def rectangles():
    pairs={D(x,y):pair(x,y) for x in G for y in G}
    assert len(pairs)==21
    A=[0,1,1,1,-1,1,1,1,-1]
    B=[1,0,0,0,1,1,0,-1,1]
    rt={v:(s[v]*value(A,v),s[v]*value(B,v)) for v in G}
    assert Counter(rt.values())=={(1,0):4,(0,1):2}
    # Test all 512 orientations, and the exact two-term construction.
    assert not any(len({s[v]*value(x,v) for v in G})==1
                   for x in product((1,-1),repeat=9))
    hist=Counter()
    for positive in range(2):
        for p,r,t in permutations(classes[positive]):
            for a,u,v in permutations(classes[positive^1]):
                rect=[(p,p),(p,a),(u,v),(r,t)]
                assert [s[x]*s[y] for x,y in rect]==[1,-1,1,1]
                assert Counter(w for i in (0,3) for m in rect[i] for w in range(9) if m>>w&1)==\
                       Counter(w for i in (1,2) for m in rect[i] for w in range(9) if m>>w&1)
                for vec in [A,B,list(range(-4,5)),list(range(1,10))]:
                    x,y,z,w=[value(vec,M)*value(vec,N) for M,N in rect]
                    assert x*w==y*z
                hist.update(pair(*item) for item in rect)
    mixture=defaultdict(Fraction)
    for F,prob in zip([G]+classes,[Fraction(1,2),Fraction(1,4),Fraction(1,4)]):
        for u,v in product(F,repeat=2):
            mixture[pair(u,v)]+=prob/len(F)**2
    assert {k:Fraction(v,hist.total()) for k,v in hist.items()}==mixture
    density=sum(cnt for (x,y),cnt in hist.items() if rt[x]==rt[y])/Fraction(hist.total())
    assert density==Fraction(5,9)
    print("unordered pair multiplicities",dict(sorted(Counter(hist.values()).items())),
          "real two-term density",density)
    print("single-real orientations excluded",2**9)


def h(u,v):
    return (-1)**((v.bit_count()+(u&v).bit_count())%2)


def shifts():
    seen=0
    for b in range(1,5):
        R=range(1<<b)
        for u,z in product(R,repeat=2):
            assert sum(h(u,v)*h(z,v) for v in R)==(1<<b if u==z else 0)
        for u,v,a,t in product(R,repeat=4):
            row=(-1)**(t.bit_count()+(a&t).bit_count()+(u&t).bit_count())
            col=(-1)**(a&v).bit_count()
            assert h(u^a,v^t)*row*col==h(u,v)
            seen+=1
    print("xor checks",seen)


# Exact Eisenstein arithmetic: (a,b) represents a+b*w with w^2+w+1=0.
def times(x,y):
    a,b=x
    c,d=y
    return a*c-b*d,a*d+b*c-b*d
def conj(x):
    return x[0]-x[1],-x[1]


def complex_test(b,extra):
    root=[(1,0),(0,1),(-1,-1)]
    phase={}
    for p in perms:
        z=(sign(p),0)
        for i,j in enumerate(p):
            z=times(z,root[i*j%3])
        phase[mask(p)]=z
    assert all(z==((-1,-1) if s[v]==1 else (0,-1)) for v,z in phase.items())
    # The extra K22 cycles: red diagonal mask 9 or blue mask 6. Edge 01
    # has value -1, cancelling the transposition sign. Red count per red
    # cycle is 2. The row-colour convention on the K33 blocks gives b.
    optional=[U for U in product((9,6),repeat=b) if U.count(9)==b//2] if extra else [()]
    terms=[]
    for T in product(G,repeat=b):
        z=(1,0)
        for M in T:z=times(z,phase[M])
        for U in optional:
            assert (b+2*U.count(9)==2*b) if extra else True
            terms.append((T+U,z))
    coeff=defaultdict(lambda:[0,0])
    for T,z in terms:
        for U,w in terms:
            key=tuple(D(x,y) for x,y in zip(T,U))
            a,c=times(z,conj(w))
            coeff[key][0]+=a
            coeff[key][1]+=c
    assert all(a>0 and c==0 for a,c in coeff.values())
    assert len(coeff)==21**b*(3 if extra else 1)
    assert all(coeff[tuple(D(x,x) for x in T)]==[1,0] for T,z in terms)
    print("modulus b,extra,terms,monomials,coefficients",
          b,extra,len(terms),len(coeff),dict(sorted(Counter(a for a,c in coeff.values()).items())))


def phase_boundary():
    # K44. Four pairwise separated relative phases per row pair must
    # occupy all quadrants equally. Enumerate the two quotient permutations.
    J=list(permutations(range(4)))
    assert not any(len({(a-b)%4 for a,b in zip(p,q)})==4 for p,q in product(J,repeat=2))
    print("four-phase permutation pairs excluded",len(J)**2)


if __name__=="__main__":
    rectangles()
    shifts()
    for b,extra in [(1,False),(2,False),(3,False),(2,True)]:
        complex_test(b,extra)
    phase_boundary()

