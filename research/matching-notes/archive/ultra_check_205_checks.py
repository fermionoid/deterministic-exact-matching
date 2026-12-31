"""Independent enumerations for round 205.  No mainline imports."""
from collections import Counter
from fractions import Fraction as F
from itertools import product


# 0..4 outer, 5..9 inner.  Left C,D are 10,11; right A,B are 12,13.
edges = [(i, (i+1)%5) for i in range(5)]
edges += [(5+i, 5+(i+2)%5) for i in range(5)]
edges += [(i, i+5) for i in range(2,5)]
edges += [(0,10),(10,11),(11,5),(1,12),(12,13),(13,6)]
assert len(edges)==19
em = [1<<i | 1<<j for i,j in edges]

def match(available):
    if not available:
        yield 0
        return
    bit = available & -available
    for j, e in enumerate(em):
        if e & bit and available & e == e:
            for sub in match(available^e):
                yield sub | 1<<j

# States at interface: 0 none, 1 AD only, 2 BC only, 3 both.
def internal(l,r):
    taken = (l&1)<<11 | (l>>1)<<10 | r<<12
    return tuple(match(16383^taken))

M = {(l,r): internal(l,r) for l,r in product(range(4),repeat=2)}
def outer(m):
    return (m & 31).bit_count()
cost = {s:Counter(outer(m) for m in ms) for s,ms in M.items()}
for l in range(4):
    print("local rows",l,[dict(cost[l,r]) for r in range(4)])
    for r in range(4):
        assert bool(cost[l,r]) == (l.bit_count()%2==r.bit_count()%2)
assert len(M[0,0])==6 and set(cost[0,0])=={0,2}
assert set(cost[1,1])==set(cost[2,2])==set(cost[2,1])=={1,2}
assert set(cost[1,2])=={1}
assert all(any(m>>i&1 for m in M[0,0]) for i in range(19))
assert all(any(not(m>>i&1) for m in M[0,0]) for i in range(19))

# Cyclic transfer tracking all red counts in bitsets.
dp = [[int(i==j) for j in range(4)] for i in range(4)]
for n in range(1,206):
    out = [[0]*4 for i in range(4)]
    for i,l,r in product(range(4),repeat=3):
        for c in cost[l,r]:
            out[i][r] |= dp[i][l] << (r.bit_count()+c)
    dp = out
    if n>=3:
        assert dp[0][0] | dp[3][3] == sum(1<<j for j in range(0,4*n+1,2))
        assert dp[1][1] | dp[2][2] == ((1<<(n+1))-1)<<(2*n)
print("all spectra checked, N=3..205")

# All ordered local shores. Discard any whose basic matching crossings vary.
def cut(s):
    return sum(((s&e).bit_count()%2)<<i for i,e in enumerate(em))
def basic_counts(s):
    return {(cut(s)&m).bit_count() for m in M[0,0]}
zero, one = set(),set()
for s in range(16384):
    values = basic_counts(s)
    if values=={0}: zero.add(s)
    if values=={1}: one.add(s)
assert zero=={0,16383}
small = {1<<i for i in range(14)}|{(1<<a)|(3<<b) for a,b in [(0,10),(5,10),(1,12),(6,12)]}
assert one == small|{16383^s for s in small}
# Signed change on replacing AB,CD by AD,BC at an interface.
def change(L,R):
    a,b = L>>12&1,L>>13&1
    c,d = R>>10&1,R>>11&1
    return (a^d)+(b^c)-(a^b)-(c^d)
assert change(0,16383)==change(16383,0)==2
survivors = {s for s in one if change(0,s)==change(s,0)==0}
assert survivors=={1<<i for i in range(14)}
print("zero / one / first-neighbor survivors", len(zero),len(one),len(survivors))
print("local shore sizes of cost one",sorted(Counter(s.bit_count() for s in one).items()))

# Rational consistency of one-step queries and four-group means.
for N in (81,89,91,101,129,201,401,1001):
    b = N//10
    hi = b - (b-2)%4
    for fixed in (0,2):
        for k in range(N//8+1):
            n=N-fixed-k
            assert n>=8*b
            for a in range(k+1):
                w=N-2-3*fixed-2*a
                p=F(w,2*n)
                assert F(1,3)<=p<=F(2,3)
                assert w%2 and 3*fixed+2*a+2*n*p==N-2
                if k<N//8:
                    assert p*(1-F(w-2,2*(n-1)))==(1-p)*F(w,2*(n-1))
                # Snapshots at extremal parameters, including unequal groups.
                if a not in {0,k} or k not in {0,N//8}: continue
                for js in product([2,hi],repeat=4):
                    B=sum(js)
                    other=(4*p-F(5,4))/3
                    assert 0<=other<=1 and (3*other+F(5,4))/4==p
                    qs=[]
                    for j in js:
                        count=F(w,2)-F(5*j,4)
                        assert count.denominator==1 and 0<=count<=n-j
                        q=(count-(B-j)*other)/(n-B)
                        assert 0<=q<=1 and abs(q-p)<=(F(5,4)-p)/3
                        assert 5*j+4*count==2*w
                        qs.append(q)
                    assert sum(qs)==4*p
print("rational local checks passed")
