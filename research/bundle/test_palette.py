"""Deterministic finite checks for palette.md, never a proof of randomness."""
from collections import Counter
from itertools import combinations, permutations, product
from math import gcd
from random import Random
from palette import alphabet, coefficient, draw_table, probe
from test_leading import all_pm, odd_sign


def check_one(n, es, weights, out):
    # Compute the signed polynomial from physical matchings, independently
    # of skew elimination, its pivot choices and its digit extraction.
    pairs = [(min(a,b),max(a,b),c) for a,b,c in es]
    matches = all_pm(n,pairs)
    data = Counter()
    for pm in matches:
        val = 1 if not odd_sign(pm,pairs) else -1
        for e in pm:
            val *= weights[e]
        data[sum(es[e][2] for e in pm)] += val
    out['inputs'] += 1
    out['matching_terms'] += len(matches)
    for k in range(n//2+1):
        result = probe(n,es,weights,k)
        assert result['value'] == data[k]
        out['queries'] += 1
        if data[k]:
            selected = result['matching']
            assert any(sorted(t)==selected for t in matches)
            assert sum(es[i][2] for i in selected)==k
            assert result['answer']=='yes'
            out['witnesses'] += 1
        else:
            assert result['answer']=='unknown'
            out['zero'] += 1


def exact_four():
    out = Counter()
    pairs = list(combinations(range(4),2))
    w = alphabet(4)
    for flags in product([-1,0,1], repeat=6):
        es = [(a,b,c) for (a,b),c in zip(pairs,flags) if c>=0]
        check_one(4,es,[w[i%4] for i in range(len(es))],out)
    # The all-blue K3,3 has six matchings, and signed unit evaluation zero.
    cube = [(i,j,0) for i in range(3) for j in range(3,6)]
    assert probe(6,cube,[1]*9,0)['answer']=='unknown'
    assert coefficient(6,cube,[3 if i==j-3 else 1 for i,j,c in cube],0)==-20
    assert probe(0,[],[],0)['answer']=='yes'
    assert probe(3,[(0,1,0),(1,2,0)],[3,5],0)['answer']=='unknown'
    return dict(out)


def seeded(seed,count):
    rng = Random(seed)
    out = Counter()
    for i in range(count):
        n = [6,8,10,12][i%4]
        es = [(a,b,rng.randrange(2)) for a,b in combinations(range(n),2)
              if rng.random()<.45]
        if len(es)>0 and i%3==1:
            u,v,c=rng.choice(es)
            es.extend([(v,u,c),(v,u,1-c)])
        rng.shuffle(es)
        if i%3==2:
            w = [rng.randrange(-5,6) for e in es]
        else:
            table=draw_table(n,5,rng,split=i%3==1)
            w = [table[min(u,v),max(u,v),c] for u,v,c in es]
        check_one(n,es,w,out)
    return dict(out)


def ratios(n):
    # An ordered triple is determined by its cross-multiplied ratio.
    s = alphabet(n)
    seen = set()
    for a,b,c in permutations(s,3):
        x,y = a-b,a-c
        g = gcd(x,y)
        key = (x//g if y>0 else -x//g,abs(y)//g)
        assert key not in seen
        seen.add(key)
    return dict(size=n,largest=max(s),triples=len(seen))


def local_count(t):
    # All coefficient choices on a box, including both exceptional slopes.
    s = alphabet(t)
    best=0
    count=0
    for a,b,c in product(range(-2,3),repeat=3):
        if not a:
            continue
        for A in (1,2,3):
            offsets=Counter(A*x-a*y*z-b*y-c*z for x,y,z in product(s,repeat=3))
            best=max(best,max(offsets.values()))
            assert max(offsets.values())<=4*t
            count+=1
    return dict(size=t,slices=count,largest_fibre=best,bound=4*t)


def square(s, rows):
    # Two by two determinant collisions on independent prime labels.
    prime = (2,3,5,7,11,13,17,19,23,29)[:s]
    assert len(prime)==s and rows%2==0
    failures=sum(a*d==b*c for a,b,c,d in product(prime,repeat=4))
    assert failures==2*s*s-s
    # For each coloured matrix and the first random block, count good
    # ordered choices without replacement. Tested only in the small case.
    checks = 0
    if rows == 4 and s==2:
        choices=list(combinations(range(rows),2))
        for flat in product([0,1],repeat=rows*rows):
            good=0
            for x,y in choices:
                for i,j in choices:
                    good += flat[x*rows+i]*flat[y*rows+j] != flat[x*rows+j]*flat[y*rows+i]
            assert good*s**4*(rows-1)**2<=len(choices)**2*(s**4-failures)*rows**2
            checks+=1
    return dict(size=s,singular=failures,assignments=s**4,matrices=checks)


def signs():
    perms = list(permutations(range(3)))
    common = [p for p in combinations(range(6),2)
              if any(a==b for a,b in zip(perms[p[0]],perms[p[1]]))]
    assert len(common)==9
    def six(w):
        ans=[]
        for p in perms:
            z=(-1)**sum(p[i]>p[j] for i,j in combinations(range(3),2))
            for i,j in enumerate(p):
                z*=w[i*3+j]
            ans.append(z)
        return ans
    checks=0
    for w in product([-1,0,1],repeat=9):
        v=six(w)
        one=sum(x!=0 for x in v)
        two=sum(v[i]+v[j]!=0 for i,j in common)
        # (2/5)(one/6)+(3/5)(two/9)=(one+two)/15
        assert one+two<=12
        if 0 not in w:
            assert two<=6
        checks+=1
    signatures = [six([(-1 if j==p[i] else 1) for i in range(3) for j in range(3)])
                  for p in perms]
    partial = []
    for a,b in product(range(3),repeat=2):
        r=[a]+[i for i in range(3) if i!=a]
        c=[b]+[j for j in range(3) if j!=b]
        w=[1]*9
        w[3*a+b]=0
        for i in (1,2):
            w[3*r[i]+c[i]]=-1
        partial.append(six(w))
    positive=six([3 if i==j else 1 for i in range(3) for j in range(3)])
    for mask in range(1,64):
        def hit(v):
            return sum(x for j,x in enumerate(v) if mask>>j&1)!=0
        pure=sum(map(hit,signatures))
        mixed=sum(map(hit,partial))
        assert pure>=4 and pure+mixed>=12 and hit(positive)
    return dict(ternary=checks,binary=2**9,subsets=63)


def run(kind,x=0,y=0):
    if kind=='four':return exact_four()
    if kind=='random':return seeded(x,y)
    if kind=='ratios':return ratios(x)
    if kind=='local':return local_count(x)
    if kind=='square':return square(x,y)
    if kind=='signs':return signs()
    raise ValueError(kind)


if __name__=='__main__':
    import json,sys
    print(json.dumps(run(sys.argv[1],*map(int,sys.argv[2:]))))
