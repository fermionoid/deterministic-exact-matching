"""Tests of modular elimination, dyadic phases and exact witnesses."""
from collections import Counter
from itertools import combinations, product
from random import Random

from phase import certificate, reduce_block, solve_phase
from verify_one_hit import brute
from verify_orientation import parity, obstruction


def span(rows, mod, width):
    return {tuple(sum(a*row.get(i,0) for a,row in zip(coefs,rows)) % mod
                  for i in range(width)) for coefs in product(range(mod),repeat=len(rows))}


def algebra(rng):
    for _ in range(250):
        mod, width = 1<<rng.randrange(1,4), rng.randrange(2,6)
        first = rng.randrange(1,width)
        rows = [{i:rng.randrange(mod) for i in range(width)} for _ in range(rng.randrange(1,4))]
        t = {i:rng.randrange(mod) for i in range(width)}
        t = {i:a for i,a in t.items() if a}
        residue, result = reduce_block(rows,t,first,mod)
        allrows = span(rows,mod,width)
        assert span(residue,mod,width) == {v for v in allrows if not any(v[first:])}
        reachable = any(all(v[i]==t.get(i,0) for i in range(first,width)) for v in allrows)
        assert reachable == (result is not None)
        if result is not None:
            assert tuple((t.get(i,0)-result.get(i,0))%mod for i in range(width)) in allrows


def check(n,edges,h,k,stats):
    matchings = list(brute(edges,set(range(n))))
    for r in range(n//2+1):
        layer = [M for M in matchings if sum(edges[i][2] for i in M)==r]
        status,phases = certificate(n,edges,r,h,k)
        if status=="phase" and layer:
            lo = min(sum(h[i] for i in M) for M in layer)
            mins = [M for M in layer if sum(h[i] for i in M)==lo]
            assert len({(sum(phases[i] for i in M)+(parity(edges,M)<<(k-1)))%(1<<k)
                        for M in mins})==1
        answer = solve_phase(n,edges,r,h,k)
        stats[answer.status] += 1
        if answer.status=="NO":
            assert not layer
        elif answer.status=="YES":
            assert status=="phase" and answer.witness in mins
        else:
            assert status=="undecided"


def petersen(t=1):
    edges = []
    for b in range(t):
        u = 10*b
        edges.extend((u+i,u+(i+1)%5,0) for i in range(5))
        edges.extend((u+i+5,u+(i+2)%5+5,0) for i in range(5))
        edges.extend((u+i,10*((b+(i==0))%t)+i+5,int(b!=0 and i==1)) for i in range(5))
    return edges


def main():
    rng, stats = Random(122630),Counter()
    algebra(rng)
    for codes in product((None,0,1),repeat=6):
        edges = [(i,j,x) for (i,j),x in zip(combinations(range(4),2),codes) if x is not None]
        check(4,edges,[0]*len(edges),rng.randrange(1,6),stats)
    for n in (6,8):
        for _ in range(12):
            edges = [(i,j,rng.randrange(2)) for i,j in combinations(range(n),2) if rng.randrange(3)==0]
            if edges:
                edges.append(edges[-1])
            check(n,edges,[rng.randrange(2) for _ in edges],rng.randrange(1,6),stats)
    print("250 modular elimination checks, small graphs",stats,flush=True)
    e = petersen()
    for k in (1,2):
        ans = solve_phase(10,e,0,exponent=k)
        assert ans.status==("YES" if k==2 else "undecided")
        print("Petersen, modulus",1<<k,ans,flush=True)
    for t in (1,2,3,4):
        e = petersen(t)
        ms = list(brute(e,set(range(10*t))))
        kappa = parity(e,tuple(range(10,15*t,15)))
        for r in range(t):
            layer = [M for M in ms if sum(e[i][2] for i in M)==r]
            assert len(layer)==len(list(combinations(range(t-1),r)))*(2+4*3**(t-1-r))
            assert len({(2*parity(e,M)+sum(i%15<5 for i in M)
                         +2*kappa*(10 in M))%4 for M in layer})==1
    print("Petersen chains up to four blocks: counts and phases passed",flush=True)
    n,e = obstruction()
    ans = solve_phase(n,e,4,exponent=3)
    assert ans.status=="NO"
    print("46-vertex negative control, modulus 8",ans,flush=True)
    # Signed integer moments pass every test in the quadratic phase system.
    e = [(i,j,0) for i in range(3) for j in range(3,6)]
    n = 6
    for p in (2,2,2,5,5,5):
        e.extend((n+i,n+(i+1)%(2*p),1-i%2) for i in range(2*p))
        n += 2*p
    reachable = {sum(e[i][2] for i in M) for M in brute(e,set(range(n)))}
    assert reachable == {2*i+5*j for i,j in product(range(4),repeat=2)}
    assert 8 not in reachable
    for k in (1,2,4,16):
        assert solve_phase(n,e,8,exponent=k).status=="undecided"
    print("48-vertex negative control, target 8, moduli 2,4,16,65536 undecided")


if __name__ == "__main__":
    main()
