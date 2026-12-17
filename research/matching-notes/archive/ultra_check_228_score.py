"""Exact signed dual calculations. Exhaust all shores on each two-hole test."""
from random import Random
from collections import Counter
from itertools import combinations
from fractions import Fraction as Q
from ultra_check_228_tree import fillings, bits, crossing, internal, pc

R = Random(2283)
C = Counter()


def check(n):
    vs = (1<<n)-1
    V = list(bits(vs))
    E = [(u+v,0) for u,v in combinations(V,2)]
    E += [(e[0],1) for e in E[:] if R.random() < 0.10]
    odd = [s for s in range(vs) if pc(s)%2]
    F = [(R.choice(odd),R.randint(1,7),R.randrange(2)) for _ in range(9)]
    d = {v:sum(z for s,z,_ in F if v & s) for v in V}
    H = {v:d[v]+R.randrange(16) for v in V}
    # One vertex can have negative H, provided the opposite endpoint pays.
    if R.random() < .5:
        H[1] = -R.randrange(12)
        for v in V[1:]:
            H[v] += d[1]-H[1]
    u = max(abs(H[v])+d[v] for v in V)
    b, l = {}, {}
    for e in E:
        t = sum(H[v] for v in bits(e[0]))
        b[e] = t - sum(z for s,z,_ in F if crossing(e,s))
        l[e] = R.randint(0,b[e])+sum(z for s,z,sgn in F if not sgn and crossing(e,s))
        assert 0 <= l[e] <= t <= 2*u
    def B(s):
        return sum(H[v] for v in bits(s))-sum(z for f,z,_ in F if pc(s&f)%2)
    pm = fillings(vs,E,())
    Nt = vs ^ sum(R.sample(V,2))
    N = R.choice(pm(Nt))
    W = pm(vs)
    k = [sum(crossing(e,s) for e in N) for s,_,_ in F]
    cap = {e:b[e]+sum(z for j,(s,z,_) in enumerate(F) if k[j]>=2 and crossing(e,s)) for e in N}
    RN = sum(b[e] for e in N)+sum(z*max(0,k[j]-1) for j,(_,z,_) in enumerate(F))
    assert abs(RN-B(vs)) <= 4*u and sum(cap.values()) <= 2*RN
    J = []
    for s in range(vs+1):
        A = internal(N,s)
        cov = sum(e[0] for e in A)
        J.append(sum(b[e] for e in A)+sum(z*2*(sum(crossing(e,t) for e in A)//2) for t,z,_ in F))
        assert J[s] == B(cov)
        assert abs(J[s]-B(s)) <= u*(2+sum(crossing(e,s) for e in N))
        assert all(J[s] >= J[s^v] for v in bits(s))
        C['shores'] += 1
    U = 0
    charged = 0
    for _ in range(4):
        scores = {e:b[e] for e in N}
        for f,z,_ in F:
            es = [e for e in N if crossing(e,f)]
            if es:
                old = internal(es,U)
                skip = R.choice(old or es)
                for e in es:
                    if e != skip:
                        scores[e] += z
        assert sum(scores.values()) == RN
        assert all(0 <= scores[e] <= min(cap[e],2*u) for e in N)
        assert sum(scores[e] for e in internal(N,U)) <= J[U]
        mu = {v:sum(scores[e] for e in N if v & e[0]) for v in V} # twice the mass
        for M in W:
            f = sum(scores[e] for e in N if e not in M)
            assert 2*f == sum(mu[v] for e in M if e not in N for v in bits(e[0]))
            assert abs(sum(l[e] for e in M)-sum(l[e] for e in N)) <= 2*f+4*u
            C['restorations'] += 1
        S = R.randrange(vs+1)
        assert J[S] + J[vs^S] <= J[vs]
        charged += sum(scores[e] for e in internal(N,S) if e not in internal(N,U))
        assert charged <= 2*RN
        U |= S
    C['graphs'] += 1


def const():
    # Scalar worst-case checks, rational arithmetic, including tiny eta.
    for eta in (Q(1,2),Q(7,8),Q(1,10**100),Q(1,2**4096)):
        rho=eta/1000
        H=2
        t=rho*H
        b=rho**6*H/10**60
        ell=rho**2*H/10**16
        K=-(-(10**17/rho**2)//1)
        gamma=b/20
        L=-(-(100/gamma)//1)
        u=gamma/(10**5*L*K)
        assert 3+4*H/ell < K
        assert 3*1000*100*1000*200000/rho**2 < K
        assert t/400-K*b > 2*b
        assert 266*b*H/ell < t/10000
        assert (14*200000*ell+49*ell**2/H) < rho**2*H/10**5
        assert b-2*K*u > 10*gamma
        assert 2*rho*H+6*u < eta/4
        assert (4*L*K+4)*u < gamma/2
        C['constant cases'] += 1


if __name__ == '__main__':
    for size in [4,6,8]:
        for _ in range(160):
            check(size)
    const()
    print(dict(sorted(C.items())))

