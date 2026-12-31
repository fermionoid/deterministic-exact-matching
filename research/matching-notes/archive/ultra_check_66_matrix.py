"""Exhaustive audit modulo success-preserving row and cut flips."""
from itertools import combinations
from collections import Counter, defaultdict


def xor_count(M,mask):
    return sum((row & mask).bit_count() % 2
               for i,row in enumerate(M) if mask>>i & 1)


def sub(n,k):
    return [sum(1 << i for i in t) for t in combinations(range(n),k)]


def extend(rows):
    # First same-side off-diagonal in each row is zero. All constraints
    # so far are only four-point failures paired with a zero reference column.
    n=len(rows)
    if n==1:
        yield (0,0)
        return
    pairs=list(combinations(range(n),2))
    row_options=(1 << (1<<(n-1)))-1
    constraints=[]
    for i,j in pairs:
        diff=sum(1<<(row>>1) for row in range(0,1<<n,2) if ((row>>i)^(row>>j))&1)
        constraints.append((i,j,(rows[i]>>j)&1,(rows[j]>>i)&1,diff))
    for col in range(1<<n):
        valid=row_options
        for i,j,x,y,diff in constraints:
            cnt=(x^((col>>i)&1))+(y^((col>>j)&1))
            if cnt==1:
                valid &= ~diff
            elif cnt==2:
                valid &= diff
            if not valid:
                break
        if valid:
            head=tuple(z|(((col>>i)&1)<<n) for i,z in enumerate(rows))
            while valid:
                bit=valid & -valid
                yield head+(2*(bit.bit_length()-1),)
                valid-=bit


def cross_list(a,b):
    # The first row and column of the rectangle are zero. Exhaust
    # the rest; no assumption about balanced triples or forest structure.
    for mask in range(1<<((a-1)*(b-1))):
        L=[0]*a
        R=[0]*b
        for i in range(1,a):
            for j in range(1,b):
                if mask>>((i-1)*(b-1)+j-1)&1:
                    L[i]|=1<<j
                    R[j]|=1<<i
        yield L,R


def four_ok(n,rows):
    # Check 3 vs 1 using actual XOR parities for ALL triples.
    return all(xor_count(rows,mask)!=2 for mask in sub(n,3))


def oddparts(n):
    return {k:sub(n,k) for k in range(1,n+1,2)}


def distinct(M,a):
    n=len(M)
    for side in [range(a),range(a,n)]:
        for i,j in combinations(side,2):
            changes={((M[l]>>i)^(M[l]>>j))&1 for l in range(n) if l!=i and l!=j}
            if len(changes)<2:
                return False
    return True


def audit(a,b,A,B):
    n=a+b
    left=oddparts(a)
    right=oddparts(b)
    sets={k:[l|(r<<a) for i in left for j in right if i+j==k
             for l in left[i] for r in right[j]] for k in range(2,n+1,2)}
    stats=Counter()
    for X,Y in cross_list(a,b):
        Rcols=tuple(y<<a for y in X)
        Lcols=tuple(Y)
        for U in A:
            top=tuple(p|q for p,q in zip(U,Rcols))
            for V in B:
                M=top+tuple((p<<a)|q for p,q in zip(V,Lcols))
                if any(xor_count(M,t)==2 for t in sets[4]):
                    continue
                stats['no24']+=1
                if any(xor_count(M,t)==3 for t in sets.get(6,[])):
                    stats['minimum6']+=1
                    if distinct(M,a):
                        stats['distinct_min6']+=1
                        assert n>=8
                    continue
                if any(xor_count(M,t)==k//2 for k in sets if k>=8 for t in sets[k]):
                    raise AssertionError((a,b,M))
                stats['no_success']+=1
    print((a,b),dict(stats),flush=True)


def audit_71(A6):
    # The only nonzero part is the 7x7 matrix. Direct bitwise count.
    five=sub(7,5)
    all7=(1<<7)-1
    stats=Counter()
    for A in A6:
        for M in extend(A):
            stats['no24']+=1
            if any(sum((M[i]&t).bit_count()&1 for i in inds)==3 for t,inds in CHECK5):
                stats['minimum6']+=1
                continue
            assert xor_count(M,all7)!=4, M
            stats['no_success']+=1
    print((7,1),dict(stats),flush=True)


CHECK5=[(m,[i for i in range(7) if m>>i&1]) for m in sub(7,5)]


if __name__=='__main__':
    side={1:[(0,)]}
    for n in range(2,7):
        side[n]=[b for a in side[n-1] for b in extend(a)]
        assert all(four_ok(n,M) for M in side[n])
        print("side",n,len(side[n]),flush=True)
    for a,b in [(5,1),(4,2),(3,3),(6,1),(5,2),(4,3),(5,3)]:
        audit(a,b,side[a],side[b])
    audit_71(side[6])
