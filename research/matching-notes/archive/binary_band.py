"""Exact binary column sums for a fixed excess of affine rank over the shorter side.

The algorithm is exponential on unrestricted instances. Its proved exponent
depends only on b=max(0,affine_rank-min(k,m-k)). No guessed cutoff is used.
"""
from itertools import combinations
from binary_middle import xor, Basis, affine_rank, paired, through_first_layer, OutsideRange

def solve(columns,k,y):
    x=tuple(columns)
    try:
        return through_first_layer(x,k,y)
    except OutsideRange:
        pass
    m=len(x)
    if k>m-k:
        a=solve(x,m-k,y^xor(x))
        if a is None:
            return None
        skip=set(a)
        return [i for i in range(m) if i not in skip]
    d=affine_rank(x)
    pairs, rest, defect=paired(x,k)
    return solve_given(x,k,y,pairs,rest,d)


def solve_given(x,k,y,pairs,rest,d,profile=False):
    """Assume 0<k<=m/2, d>=k, complete disjoint index cover and required rank."""
    b=d-k
    assert b>=0 and k==len(pairs) and sorted([i for p in pairs for i in p]+list(rest))==list(range(len(x)))
    diffs=[x[i]^x[j] for i,j in pairs]
    basis=Basis(diffs)
    assert len(basis)==k or (not rest and len(basis)==k-1 and not xor(diffs))
    L=1<<(b+1)
    B=L*L+12*L
    cap=min(k,1000*(B+b+1)-1 if rest else 2*B)
    # Extend a basis of pair differences to encode quotient and coefficients.
    # Among coordinates 0..k-1, one may be unused when xor(diffs)==0.
    origin=x[0]
    next_bit=k
    for v in x:
        if basis.add(v^origin,1<<next_bit):
            next_bit+=1
    assert len(basis)==d
    coeff=[basis.reduce(v^origin)[1] for v in x]
    rem,rhs=basis.reduce(y^(origin if k%2 else 0))
    if rem:
        return None
    rhs ^= xor(coeff[i] for i,_ in pairs)
    for h in range(cap+1):
        for t in range(h%2,min(h,len(rest))+1,2):
            for J in combinations(rest,t):
                base=rhs ^ xor(coeff[i] for i in J)
                for I in combinations(range(k),h):
                    a=base ^ xor(coeff[pairs[i][0]] for i in I)
                    if a>>k or 2*sum(a>>i&1 for i in I)!=h-t:
                        continue
                    ans=list(J)
                    for i,p in enumerate(pairs):
                        bit=(a>>i)&1
                        if i not in I:
                            ans.append(p[bit])
                        elif bit:
                            ans.extend(p)
                    assert len(ans)==len(set(ans))==k and xor(x[i] for i in ans)==y
                    return (ans,h,t) if profile else ans
    return None
