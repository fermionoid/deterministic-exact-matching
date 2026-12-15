"""Counterexample to line 52, constructed from an original binary-column input."""
from itertools import product
from functools import reduce
from operator import xor

def indices(v):
    while v:
        b = (v & -v)
        yield b.bit_length()-1
        v ^= b

def lin(cols, v):
    return reduce(xor, (cols[i] for i in indices(v)), 0)

def kernel(cols):
    pivots = {}
    for j,x in enumerate(cols):
        u = 1 << j
        while x:
            h = x.bit_length()-1
            if h not in pivots:
                pivots[h] = (x,u)
                break
            z,b = pivots[h]
            x ^= z
            u ^= b
        else:
            yield u

def block(i):
    return 15 << (4*i)

def instance(patterns):
    n = 4 + 4*len(patterns)
    # Construct C by rows. Every block uses the same 3-cycle beating a sink.
    R = [0]*n
    for j in range(1+len(patterns)):
        for i,mask in enumerate([10,12,9,0]):
            R[4*j+i] |= mask << (4*j)
        if not j:
            continue
        z = patterns[j-1]
        assert z.bit_count() % 2 == 0 and z < 16
        for i in range(4):
            R[4*j+i] |= ((1 << (4*j))-1) ^ z
            if z >> i & 1:
                R[i] |= block(j)
    C = [sum(((row >> j)&1) << i for i,row in enumerate(R)) for j in range(n)]
    for j in range(n):
        assert R[j] ^ C[j] == ((1<<n)-1) ^ (1<<j)
        assert R[j] >> j & 1 == 0
    s0 = 15
    tags = [1,2,4]+[0]*(n-3)
    u = [x ^ (t<<n) for x,t in zip(C,tags)]
    columns = u + [a ^ (1<<i) for i,a in enumerate(u)]
    y = lin(u,(1<<n)-1) ^ (7<<n)
    K = list(kernel([2*x+1 for x in columns]))
    assert len(K) == n-4 and all((x & z).bit_count()%2 == 0 for x in K for z in K)
    assert lin(C,s0) == 0
    T = [2*x + 1 for x in tags]
    assert lin(T,s0) == 14
    # Greedy: all four columns in any later block are in one group at its turn.
    for j in range(1,1+len(patterns)):
        old = (1<<(4*j))-1
        assert len({(C[i]&old,T[i]) for i in indices(block(j))}) == 1
        assert not (lin(C,block(j)) & (old | block(j)))

    def test(masks):
        s = sum(v << (4*j) for j,v in enumerate(masks,1)) ^ s0
        assert lin(T,s) == 14 and reduce(xor,masks,0) == 0
        a = lin(C,s)
        pick = ((1<<n)-1) ^ s ^ a ^ (a<<n)
        assert lin(columns,pick) == y
        g_old = 4-2*(a & s0).bit_count()
        added = (s ^ s0).bit_count() - 2*(a & (s ^ s0)).bit_count()
        assert g_old + added == n-pick.bit_count()
        return added, g_old, pick.bit_count()
    return n,y,columns,test

def main():
    for m in [3,112]:
        n,y,cols,test = instance([0,15,3]+[0]*(m-3))
        print('n',n,'first closed walk (7,1,6)',test([7,1,6]))
        assert test([7,1,6]) == (-4,-4,n+8)
        if m == 3:
            print('columns',cols,'target',y)
            attempts = [test([i,j,i^j]) for i,j in product(range(16), repeat=2)]
            print('first 3 blocks, modeled -4, actual hits',
                  sum(x == -4 for x,g,w in attempts),sum(x == -4 and w == n for x,g,w in attempts))
            assert not any(x == -4 and w == n for x,g,w in attempts)
        else:
            assert test([0,0,0,7,1,6]) == (-4,4,n)
            print('after including base columns in type',test([0,0,0,7,1,6]))
    # A larger symbolic counterexample. Greedy selection in the even subspace.
    h = 640
    k = 2*h-4
    q = k + 2
    M = 16*(q+1)
    from math import comb
    bad = sum(comb(M-1,j) for j in range(16)) * sum(comb(h,j) for j in range(35))
    assert bad < (1<<(h-1))
    print('base size',k,'blocks',M,'excluded vectors at most',bad.bit_length(),'bits vs',h-1)

if __name__ == '__main__':
    main()
