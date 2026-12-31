"""GF(2) coefficient screen after clearing the common Cauchy denominator."""
from itertools import combinations
import sys


def matching(V):
    if not V:
        yield ()
        return
    i=V[0]
    for t in range(1,len(V)):
        for m in matching(V[1:t]+V[t+1:]):
            yield ((i,V[t]),)+m


def test(n):
    V=tuple(range(2*n))
    z=[4*n*n*i+i*i for i in V]
    gap={(i,j):z[j]-z[i] for i,j in combinations(V,2)}
    assert len(set(gap.values()))==len(gap)
    shift=sum(z[::2])
    piv={};total=0
    for M in matching(V):
        X=set(M)
        word=1<<(shift-sum(z[i] for i,j in M))
        for e,h in gap.items():
            if e not in X:word^=word<<h
        while word:
            t=word.bit_length()
            if t not in piv:
                piv[t]=word
                break
            word^=piv[t]
        total+=1
    print('n, matchings, binary rank',n,total,len(piv),flush=True)


if __name__=='__main__':
    for n in range(2,int(sys.argv[1])+1):test(n)
