"""Direct checks of the odd-gap examples, both seams included."""
from itertools import combinations

def ok(L,R):
    u=[i for i,z in enumerate(L) if z in R]
    return all((v-u0)%2 for u0,v in zip(u,u[1:]+[u[0]+len(L)]))

def family(A,B,k):
    assert len(A)==len(B)==len(set(A)) and set(A)==set(B)
    def generate(prefix,p):
        if len(prefix)==k:
            R=frozenset(prefix)
            assert ok(A,R)
            if ok(B,R):yield R
            return
        for i in range(p,len(A)-k+len(prefix)+1,2 if prefix else 1):
            yield from generate(prefix+[A[i]],i+1)
    return list(generate([],0))

def forced(k):
    h=3*k-4
    x,y=h,h+1
    A=[x,y]+list(range(h))
    B=[x,y]+[(1+2*i)%h for i in range(h)]
    S={x,*range(3,k+2)}
    assert len(S)==k and ok(A,S) and ok(B,S)
    F=family(A,B,k)
    assert all(x in T for T in F)
    print("forced",k,len(F),sorted(set.intersection(*(set(U) for U in F))))

def step(k):
    for n in (3*k-4,3*k-2,3*k):
        A=list(range(n))
        B=[2*i%n for i in A]
        F=family(A,B,k)
        print('step',n,k,len(F))
        if n==3*k-4:assert F==[]
        elif n==3*k-2:assert F
        else:
            assert set(F)=={frozenset(range(c,n,3)) for c in range(3)}
            for S in F:
                for L in (A,B):
                    for j in range(n):
                        M=L[j+1:]+L[:j]
                        assert sum((u in S)!=(v in S) for u,v in zip(M[::2],M[1::2]))>=k-1

def missed():
    B=[0,2,4,1,3,6,9,12,8,10,7,5,11]
    A=list(range(13))
    assert all((a-b)%13 not in (1,12) for a,b in zip(B,B[1:]+B[:1]))
    f=[list(s) for s in combinations(A,5) if ok(A,s) and ok(B,s)]
    assert f and all(7 not in s for s in f)
    print('no common edge, cannot keep 7',len(f),f)

if __name__=='__main__':
    for k in (3,5,7,9):
        forced(k)
        step(k)
    missed()

