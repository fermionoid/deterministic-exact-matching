"""Independent tests for terminal_uniform.md. No project modules required."""
from functools import lru_cache
from itertools import combinations


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length()-1
        mask -= low


def pair_vertices(index_mask):
    return sum(3 << (2*i) for i in bits(index_mask))


def matching_data(n, nonbase, removed=0):
    # M_i = (2i,2i+1). Keep parallel copies of M when supplied in nonbase.
    edges = [(2*i,2*i+1) for i in range(n//2)] + list(nonbase)
    adj = [[] for _ in range(n)]
    for j,(a,b) in enumerate(edges):
        if j<n//2 and (1<<j)&removed:
            continue
        adj[a].append((b,j))
        adj[b].append((a,j))

    @lru_cache(None)
    def pm(mask):
        if not mask:
            return (0,)
        a = next(bits(mask))
        return tuple(S | (1<<i) for b,i in adj[a] if mask&(1<<b)
                     for S in pm(mask^(1<<a)^(1<<b)))

    @lru_cache(None)
    def covered(mask):
        if not mask:
            return 0
        a = next(bits(mask))
        rest = mask^(1<<a)
        best = covered(rest)
        for b,_ in adj[a]:
            if rest&(1<<b):
                best=max(best,2+covered(rest^(1<<b)))
        return best
    return pm,covered


def parameters(pm, P):
    # One nonempty difference contains a cycle, and any cycle alone is flippable.
    changes={P & ~S for S in pm(pair_vertices(P))} - {0}
    @lru_cache(None)
    def pack(allowed):
        return max([0]+[1+pack(allowed^C) for C in changes if C&allowed==C])
    pins=[S for S in range(P+1) if S&P==S and all(S&C for C in changes)]
    tau=min(S.bit_count() for S in pins)
    return pack(P),tau,{S for S in pins if S.bit_count()==tau}


def small():
    n=6
    choices=list(combinations(range(n),2))
    count=0
    for g in range(1<<len(choices)):
        extra=[choices[i] for i in bits(g)]
        pm,_ = matching_data(n,extra)
        nu,tau,all_T=parameters(pm,7)
        if tau != 2:
            continue
        for T in all_T:
            count+=1
            pm2,_=matching_data(n,extra,T)
            assert pm2(63)
    print("n=6 graphs, min size-two forcing sets checked",1<<len(choices),count)


EXTRA=((5,6),(2,4),(3,7),(0,4),(1,5),(0,7),(1,6))


def example(copies):
    n=8*copies
    P=(1<<(n//2))-1
    T=sum(3<<(4*i) for i in range(copies))
    E=[(a+8*j,b+8*j) for j in range(copies) for a,b in EXTRA]
    pm,_=matching_data(n,E)
    nu,tau,mins=parameters(pm,P)
    assert (nu,tau)==(copies,2*copies) and T in mins
    tt=0
    for I in range(P+1):
        p,t,_=parameters(pm,I)
        if p<copies:
            tt=max(tt,t)
    PM,covered=matching_data(n,E,T)
    U=pair_vertices(P^T)
    X=pair_vertices(T)
    assert len(PM(U))==1
    defects={}
    J=X
    while True:
        # A maximum matching saturating U can be found by taking the best subset of J.
        h=0
        Y=J
        while True:
            if PM(U|Y):
                h=max(h,Y.bit_count())
            if not Y:
                break
            Y=(Y-1)&J
        assert covered(U|J)==U.bit_count()+h
        defects[J]=J.bit_count()-h
        if not J:
            break
        J=(J-1)&X
    sequence=[defects[pair_vertices(T&((1<<j)-1))] for j in range(n//2+1)
              if j==0 or T&(1<<(j-1))]
    assert sequence==([0,0,2] if copies==1 else [0,0,2,2,4])
    print("n, PM count, nu, tau, t, J count, deficiencies",
          n,len(pm((1<<n)-1)),nu,tau,tt,len(defects),sequence)


def schur(x):
    # With terminal edges removed, U=4..7. Compute Pfaffian ratios exactly.
    w=dict.fromkeys(EXTRA+((4,5),(6,7)),1)
    w[(0,4)]=x
    def pf(I):
        if not I:
            return 1
        return sum((-1)**(j+1)*w.get((I[0],I[j]),0)*pf(I[1:j]+I[j+1:]) for j in range(1,len(I)))
    U=(4,5,6,7)
    assert pf(U)==1
    v=[pf((i,j)+U) for i,j in combinations(range(4),2)]
    a,b,c,d,e,f=v
    assert a*f-b*e+c*d==pf(tuple(range(8)))==0
    print("x04, upper triangle, det(cross)",x,v,b*e-c*d)
    assert b*e-c*d==x-1


if __name__ == '__main__':
    schur(1)
    schur(2)
    for copies in (1,2):
        example(copies)
    small()

