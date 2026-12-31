"""Round 86. An independent finite certificate for B=14,26.
Use CRT descriptions, not large dense matching matrices. Only standard library.
"""
from itertools import combinations
from math import gcd, factorial, prod, isqrt


def params(B):
    M=B*B-1
    h=2*B-3
    Q=(B-2)//12
    R=B-2+4*Q
    return M,h,Q,R,(1,B,1-M,B-M)


def shifts(B):
    M,h,Q,R,A=params(B)
    assert h-6*Q>R and h-2*Q>R
    reachable={0}
    k_nonzero={0}
    latest={}
    data={}
    for k in range(1,h+2):
        k_nonzero={v+a for v in k_nonzero for a in A}
        if k<=h:
            assert 0 not in k_nonzero
            reachable.update(k_nonzero)
            latest.update(dict.fromkeys(k_nonzero,k))
            assert k-min(latest.values())<=B-2
            if k in (h-2,h-1,h):data[k]=set(reachable)
        else:assert 0 in k_nonzero
    print("B,h,Q,R,h-R,true shifts,max #zeros needed",
          B,h,Q,R,h-R,len(reachable),h-min(latest.values()))
    assert min(reachable)==h*(1-M) and max(reachable)==h*B
    return data


def det_mod(A,p):
    a=[list(row) for row in A]
    v=1
    for j in range(len(a)):
        k=next((i for i in range(j,len(a)) if a[i][j]%p),None)
        if k is None:return 0
        if k!=j:
            a[k],a[j]=a[j],a[k]
            v=-v
        v=v*a[j][j]%p
        b=pow(a[j][j],-1,p)
        for i in range(j+1,len(a)):
            c=a[i][j]*b%p
            for u in range(j,len(a)):
                a[i][u]=(a[i][u]-c*a[j][u])%p
    return v


def residual_coeff(ell,k,A):
    # ell-k positions with mandatory nonzero offset, k arbitrary.
    C={0:1}
    for i in range(ell):
        D={}
        for t,w in C.items():
            for a in (A if i>=k else A+(0,)):
                D[t+a]=D.get(t+a,0)+w
        C=D
    assert sum(C.values())==5**k*4**(ell-k)
    return C


def certificate(B,data):
    M,h,Q,R,A=params(B)
    assert Q in (1,2)
    p=next(j for j in range(h+1,2*h+1) if all(j%i for i in range(2,isqrt(j)+1)))
    # One Vandermonde modulus and 2h cyclic permutation moduli.
    base=factorial(2*h)*5**h
    modules=[p]+[1+i*base for i in range(1,2*h+1)]
    assert all(gcd(u,v)==1 for u,v in combinations(modules,2))
    modulus=prod(modules)
    # Each CRT idempotent selects the indicated modulus.
    ids=[]
    for i,m in enumerate(modules):
        k=modulus//m
        elem=k*pow(k,-1,m)
        assert all(elem%d==int(i==j) for j,d in enumerate(modules))
        ids.append(elem)
    assert sum(ids)%modulus==1

    # At p the two h by R matrices are the first R Vandermonde columns.
    U=[[pow(i,j,p) for j in range(R)] for i in range(1,h+1)]
    H=[[sum(a*b for a,b in zip(v,w))%p for w in U] for v in U]
    D=det_mod([row[:R] for row in H[:R]],p)
    assert D==prod((b-a)**2 for a,b in combinations(range(1,R+1),2))%p!=0
    # Direct order test on h-R zero-offset positions. The identity is a
    # polynomial of degree <=h<p, so these h+1 residues check all coefficients.
    for t in range(h+1):
        T=[row.copy() for row in H]
        for i in range(R,h):T[i][i]+=t
        assert det_mod(T,p)==D*pow(t,h-R,p)%p

    C=residual_coeff(h,R,A)
    J=residual_coeff(h-1,R-1,A)
    assert C.keys()==data[h]-{0}
    assert J.keys()==data[h-1]-{0}
    assert min(C.values())>0 and min(J.values())>0
    assert max(max(C.values()),max(J.values()))<min(modules[1:])
    # For every specified row/col pair and offset, one allowed residue
    # selects that pair and lets it use any one of the five offsets.
    covered=set()
    sample=[None]*(2*h+1)
    sample[0]=(U[0][0],U[-1][0],1)
    for shift in range(h):
        pi=[(i+shift)%h for i in range(h)]
        assert sorted(pi)==list(range(h))
        for g,S in enumerate((list(range(R)),list(range(h-R,h)))):
            m=1+2*shift+g
            # Dense construction of the two sparse factors, then a product.
            V=[[int(i==r) for r in S] for i in range(h)]
            W=[[int(j==pi[r]) for r in S] for j in range(h)]
            for i in range(h):
                nonzero=[r for r,a in enumerate(V[i]) if a]
                for j in range(h):
                    hij=sum(W[j][r] for r in nonzero)
                    assert hij==int(i in S and pi[i]==j)
                    if hij:covered.update((i,j,a) for a in A+(0,))
            sample[m]=(V[0][0],W[-1][0],int(pi[0]==0))
    assert len(covered)==5*h*h
    # Cross-check actual lifted sample entries; 0 residues are lifted to
    # modulus if needed. Other entries use the identical CRT rule.
    for vals in zip(*sample):
        u=sum(a*b for a,b in zip(vals,ids))%modulus or modulus
        assert u>0 and all(u%m==a for a,m in zip(vals,modules))
    # The support for ANY one-tree allowed set is the union over its
    # admissible offset shifts of these residual supports. Check at most
    # 32 masks. A second test can leave a nonzero contribution only with
    # a nonzero residual shift on the remaining h-2 trees on each shore.
    after_two=residual_coeff(h-2,R,A)
    assert after_two.keys()==data[h-2]-{0}
    for a in A+(0,):
        assert all(t+a in J for t in after_two)
    for mask in range(32):
        keep=set()
        for i,a in enumerate(A+(0,)):
            if mask>>i&1:keep.update(t+a for t in J)
        assert keep<=C.keys()
    print("certificate B, p, CRT bits, entry bits<=, covered, full, residual, R-minor",
          B,p,modulus.bit_length(),2*modulus.bit_length()+R.bit_length(),
          len(covered),len(C),len(J),D)


def countercheck(B):
    # The all-zero-shift rank condition alone does not suffice for generic
    # simultaneous support: W_B rank h-1 loses the unique maximum degree.
    M,h,Q,R,A=params(B)
    p=next(j for j in range(h+1,2*h+1) if all(j%i for i in range(2,isqrt(j)+1)))
    G=[[sum(pow(i*j,k,p) for k in range(h-1))%p
        for i in range(1,h+1)] for j in range(1,h+1)]
    assert det_mod(G,p)==0
    old=det_mod([row[:-1] for row in G[:-1]],p)
    G[-1][-1]+=1
    assert det_mod(G,p)==old!=0
    print("bad W_B: B, true maximum, new leading coeff mod p",B,h*(M+B),old)


if __name__=="__main__":
    for B in [14,26,38,50]:
        data=shifts(B)
        if B<=26:
            certificate(B,data)
            countercheck(B)

