from itertools import product, permutations
from random import Random
from collections import Counter
from double_word import build_word, dominoes, interleaves


def full_matchings(n, edges):
    incident = [[] for _ in range(n)]
    for i, (u, v, c) in enumerate(edges):
        if u != v:
            incident[u].append((i,v))
            incident[v].append((i,u))
    def generate(S):
        if not S:
            yield ()
            return
        a = min(S)
        for i,b in incident[a]:
            if b in S:
                for M in generate(S-{a,b}):
                    yield tuple(sorted((i,) + M))
    yield from generate(set(range(n)))


def sample_inputs():
    R = Random(227)
    for n in [0,1,2,3,4,5,6,8]:
        for i in range(35):
            E = [(u,v,R.randrange(2)) for v in range(n) for u in range(v+1)
                 if (i%2 or (u+v)%2) and R.random()<0.55]
            if n%2==0 and i%3:
                E += [(2*j,2*j+1,R.randrange(2)) for j in range(n//2)]
            R.shuffle(E)
            yield n,E


def characterizations(n):
    # Match across indices linked by a shift using interleaving vs complementary minors.
    for pi in permutations(range(n)):
        W = [None]*(2*n)
        for i,p in enumerate(pi):
            W[2*i] = W[2*p+1] = i
        for mask in range(1<<n):
            X = [i for i in range(n) if (mask>>i)&1]
            expected = dominoes(W,set(range(n))-set(X)) is not None
            assert interleaves(pi, X) == expected
            # Sparse matrix over F2, restricted by deletion mask.
            pivots = {}
            for r in range(n):
                if mask>>r&1:
                    continue
                x = ((3<<pi[r]) & ((1<<n)-1)) & ~mask
                while x:
                    j = x.bit_length()
                    if j not in pivots:
                        pivots[j] = x
                        break
                    x ^= pivots[j]
            assert expected == (len(pivots)==n-len(X))
            yield 1


def test():
    stats=Counter()
    for n, E in sample_inputs():
        MS=list(full_matchings(n,E))
        for r in range(-1,n//2+2):
            I=build_word(n,iter(E),r)
            stats['words']+=1
            assert Counter(I.word)==Counter({j:2 for j in range(I.size)})
            assert all(a!=b for a,b in zip(I.word,I.word[1:]))
            bi=len(set(I.word[::2]))==I.size
            assert not all((u+v)%2 or u==v for u,v,c in E) or bi
            for M in MS:
                if sum(E[i][2] for i in M)!=r:
                    continue
                D=I.lift(M)
                assert I.project(D)==M
                stats['recovered']+=1
                if bi:
                    K=[j for j,a in enumerate(I.word[::2]) if a not in D]
                    assert I.project_positions(K)==M
                    stats['permutation']+=1
    for L in range(3,15):
        W=[a for j in range(L) for a in (j,(j-1)%L)]
        for mask in range(1,1<<L):
            D={j for j in range(L) if mask>>j&1}
            for left,right in product([0,1],repeat=2):
                if left and W[0] not in D or right and W[-1] not in D:
                    continue
                if dominoes(W[left:2*L-right],D) is not None:
                    assert left==right and len(D)>=(L+1)//2
                    stats["guard"]+=1
    stats['permutation_checks']=sum(sum(characterizations(n)) for n in range(8))
    print(stats)


if __name__=="__main__":
    test()
