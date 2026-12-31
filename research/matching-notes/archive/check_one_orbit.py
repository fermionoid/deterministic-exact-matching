from collections import Counter
from itertools import permutations
from one_orbit import build_orbit, tour, cycles
from check_double_word import full_matchings, sample_inputs

def single(p):
    j=0
    seen=set()
    while j not in seen:
        seen.add(j)
        j=p[j]
    return j==0 and len(seen)==len(p)


def assert_orbit(W):
    assert W[0]==W[-1]
    assert all(x!=y for x,y in zip(W,W[1:]))
    loc={}
    for i,a in enumerate(W):
        loc.setdefault(a,[]).append(i)
    assert sorted(loc)==list(range(len(W)//2))
    assert all(len(L)==2 for L in loc.values())
    j=0
    seen=set()
    while j not in seen:
        assert (j^1) not in seen
        seen.update((j,j^1))
        u,v=loc[W[j^1]]
        j=u^v^(j^1)
    assert j==0 and len(seen)==len(W)


def check():
    C=Counter()
    for n in range(1,9):
        for p in permutations(range(n)):
            odd=sum(a>b for i,a in enumerate(p) for b in p[i+1:])%2
            try:
                q=tour(p)
            except ValueError:
                assert odd
                C['odd']+=1
            else:
                assert not odd and single(q) and single([p.index(j) for j in q])
                C['tours']+=1
    for n,E in sample_inputs():
        solutions=list(full_matchings(n,E))
        for r in range(n//2+1):
            T=build_orbit(n,iter(E),r)
            assert_orbit(T.word)
            C['words']+=1
            bi=len(set(T.word[::2]))==T.size
            if bi:
                pi,t=T.permutation()
                assert single(pi) and pi[0]==T.size-1
                assert all(a not in (i,i-1) for i,a in enumerate(pi))
                C['permutations']+=1
            assert bi or not all((u+v)%2 or u==v for u,v,c in E)
            for M in solutions:
                if sum(E[i][2] for i in M)==r:
                    D=T.lift(M)
                    assert T.project(D)==M
                    C['recovered']+=1
                    if bi:
                        X=[i for i,v in enumerate(T.word[::2])if v not in D]
                        assert T.project_positions(X)==M
                        C['recovered_pi']+=1
    print(C)

if __name__=='__main__':
    check()
