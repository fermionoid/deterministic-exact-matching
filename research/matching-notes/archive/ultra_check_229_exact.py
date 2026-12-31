"""Read the shortlists produced by count.cpp. Independent simple-cycle enumeration
and integer Leibniz expansion. No external packages."""
from collections import Counter
from functools import lru_cache
from pathlib import Path
import sys


def single(pi):
    a, used = 0, set()
    while a not in used:
        used.add(a)
        a = pi[a]
    return a == 0 and len(used) == len(pi)


def families(Q):
    m = len(Q)
    assert single(Q) and single([(x-1) % m for x in Q])
    simple = []

    def walk(root, v, p, q):
        for w, a, b in [((v+1)%m, p | (1 << v), q), (Q[v], p, q | (1 << v))]:
            if w == root:
                simple.append((a,b))
            elif w > root and not (a | b) >> w & 1:
                walk(root, w, a, b)
    for r in range(m):
        walk(r,r,0,0)
    sets = [(0,0,1)]
    for a,b in simple:
        sets += [(p|a,q|b,-sgn) for p,q,sgn in sets if not (a|b)&(p|q)]
    assert len({p|q for p,q,sgn in sets if (p|q).bit_count()<m}) == len(sets)-2
    return sets


@lru_cache(None)
def dp(x,y,z):
    # (Y+a)^x (Y+b)^y (Y+a+b)^z, omit the exponent of Y.
    poly = {(0,0):1}
    for factors, da, db in [(x,1,0),(y,0,1),(z,1,1)]:
        for _ in range(factors):
            out = Counter(poly)
            for (i,j),val in poly.items():
                if da:
                    out[i+1,j] += val
                if db:
                    out[i,j+1] += val
            poly = out
    return poly


def exact(Q,d):
    n=len(Q)
    all_t=families(Q)
    layer=[(p,q,s) for p,q,s in all_t if (p|q).bit_count()==d]
    result=Counter()
    pinned=Counter()
    for p,q,sign in layer:
        j=p.bit_count()
        for i in range(n):
            if (p|q)>>i&1:
                pinned[j,i, ((p>>i)&1)] += sign
        # Non-loop off-diagonal choices form a second cycle family,
        # with no common arc but possibly common vertices.
        for r,t,s in all_t:
            if p&r or q&t:
                continue
            h=r|t
            x=(q&~h).bit_count()
            y=(p&~h).bit_count()
            z=n-(p|q|h).bit_count()
            w1,w2=r.bit_count(),t.bit_count()
            for (i,k),num in dp(x,y,z).items():
                result[j,i+w1,k+w2] += sign*s*num
    result={k:v for k,v in result.items() if v}
    special=Counter()
    for (j,i,h),num in result.items():
        special[j,n-i-h] += num
    special={k:v for k,v in special.items() if v}
    return layer,result,special,any(pinned.values())


def verify(paths):
    stats=Counter()
    record={}
    for path in paths:
        for line in Path(path).read_text().splitlines():
            assert line.startswith('C ')
            m,d,total,*Q=map(int,line.split()[1:])
            assert m==len(Q)
            ts,poly,one,pinned = exact(Q,d)
            assert total==len(ts)
            assert poly and one
            assert any(a+b==m-1 for j,a,b in poly)
            coeff=[sum(c*3**power for (u,power),c in one.items() if u==j) for j in range(d+1)]
            assert any(c%1000003 for c in coeff)
            k=min(i+h for _,i,h in poly)
            lo=min(i for _,i in one)
            hi=max(i for _,i in one)
            assert k>=3 and m-hi>=3 and lo>=1
            stats[m,d,k,m-hi,lo,pinned]+=1
            for kind,value in [('full',k),('one',m-hi),('order',lo)]:
                key=(kind,m)
                if key not in record or record[key][0]<value:
                    record[key]=value,d,Q,one,coeff
    for key in sorted(stats):
        print(key,stats[key])
    for key in sorted(record):
        print(key,record[key])


if __name__ == '__main__':
    if len(sys.argv)>1:
        verify(sys.argv[1:])
    else:
        verify(Path(__file__).parent/f'ultra_check_229_survive{m}.txt' for m in [11,13])

