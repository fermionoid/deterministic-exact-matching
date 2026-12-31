"""Check the two circle identities over integers and a prime field. Python 3.11."""
from itertools import combinations, permutations, product
from random import Random
from math import prod

MOD = 1000003
def inv(a):
    return pow(a, -1, MOD)

def det(A):
    A = [[x%MOD for x in row] for row in A]
    val = 1
    for i in range(len(A)):
        k = next((j for j in range(i, len(A)) if A[j][i]), None)
        if k is None:
            return 0
        if k != i:
            A[i], A[k] = A[k], A[i]
            val *= -1
        val = val*A[i][i]%MOD
        v = inv(A[i][i])
        for j in range(i+1, len(A)):
            a = A[j][i]*v%MOD
            for h in range(i+1, len(A)):
                A[j][h] = (A[j][h] - a*A[i][h])%MOD
    return val%MOD

def sub(A, J):
    return [[A[i][j] for j in J] for i in J]

def dist(U):
    n = len(U)
    C = [[0]*n for _ in range(n)]
    for i in range(n):
        j = i
        for h in range(n):
            if h>0 and i==j: return None
            C[j][i] = h
            j = U[j]
    return C

def cycle(pairs):
    d = {}
    for a,b in pairs:
        d.setdefault(a, []).append(b)
        d.setdefault(b, []).append(a)
    seen, stack = set(), [0]
    while stack:
        v = stack.pop()
        if v in seen: continue
        seen.add(v)
        stack.extend(d[v])
    return len(seen)==len(d)

def truth(D,S):
    hits=sorted(w for i in S for w in D[i])
    return all((a-b)%2 for a,b in zip(hits,hits[1:]+hits[:1]))

def bip(p):
    n = len(p)
    U,V = [(i+1)%n for i in p], list(map(p.index,range(n)))
    X,Y = dist(U), dist(V)
    if X is None or Y is None: return 0
    D = [(2*i, 2*j+1) for i,j in enumerate(p)]
    A = [[n-X[i][j]-Y[i][j] if i!=j else 0 for j in range(n)] for i in range(n)]
    B = [[(U[j]==i)-(V[i]==j) for j in range(n)] for i in range(n)]
    ys = [3,79]
    H = {y:[[ (pow(y,X[i][j],MOD)-pow(y,n-Y[i][j],MOD))*inv(1-pow(y,n,MOD))%MOD
              if i!=j else 0 for j in range(n)] for i in range(n)] for y in ys}
    for w in range(1,1<<n):
        S = [i for i in range(n) if w>>i&1]
        J = [i for i in range(n) if not (w>>i&1)]
        tau = list(range(1,2*n))+[0]
        signs = [0]*(2*n)
        for i in S:
            a,b = D[i]
            signs[a],signs[b] = 1,-1
            tau[a],tau[b] = tau[b],tau[a]
        sums = []
        for i in range(2*n):
            if tau[i] is None:continue
            a,v = i,0
            while tau[a] is not None:
                v += signs[a]
                tau[a], a = None, tau[a]
            sums.append(v)
        assert truth(D,S) == (sum(map(abs,sums))==2*len(S)) == bool(det(sub(B,J)))
        z = sums[0]**2 if len(sums)==2 else 0
        assert det(sub(A,J))*pow(n,2-len(J),MOD)%MOD == z
        for y in ys:
            assert (1-y**n)*(1-pow(y,-n,MOD))*det(sub(H[y],J))%MOD == prod(1-pow(y,s,MOD) for s in sums)%MOD
    return 2**n-1

def allmatch(L):
    if not L:
        yield []
    else:
        for j in range(1,len(L)):
            for W in allmatch(L[1:j]+L[j+1:]):
                yield [(L[0],L[j])]+W

def pfsign(M):
    seq = [u for a,b in M for u in (a,b)]
    return (-1)**sum(x>y for i,x in enumerate(seq) for y in seq[i+1:])

def general(D,F,G):
    n = len(D)
    P = [(2*a,2*b) for a,b in F]+[(2*a+1,2*b+1) for a,b in G]
    assert pfsign(P)==-1
    for w in range(1,1<<n):
        S = [i for i in range(n) if w>>i&1]
        Q = []
        for i,(a,b) in enumerate(D):
            if i in S:
                Q.extend([(2*a,2*b,1,i),(2*a+1,2*b+1,-1,i)])
            else: Q.extend([(2*a,2*a+1,0,i),(2*b,2*b+1,0,i)])
        assert pfsign([e[:2] for e in Q])==(-1)**len(S)
        steps={}
        for a,b in P:
            steps[a]=b
            steps[b]=a
        used=set()
        qi={a:h for h,e in enumerate(Q) for a in e[:2]}
        sc,eta,bits = [],[],[]
        for i in range(4*n):
            if i in used:continue
            a,s,flip=i,0,0
            swapped=[]
            while a not in used:
                b=steps[a]
                used.update([a,b])
                u,v,t,j=Q[qi[b]]
                s+=t
                if t: flip ^= 1<<j
                swapped.append((u,v))
                a=v if b==u else u
            V={a for e in swapped for a in e}
            sc.append(s)
            eta.append(pfsign(swapped)*pfsign([e for e in P if e[0] in V]))
            bits.append(flip)
        assert prod(eta)==(-1)**(len(S)+1)
        assert sum(sc)==0
        assert truth(D,S)==(sum(map(abs,sc))==2*len(S))
        reachable={tuple(a*(-1)**((x&b).bit_count()%2) for a,b in zip(eta,bits)) for x in range(1<<n) if not x&~w}
        assert len(reachable)==2**(len(sc)-1)
        for pat in reachable:
            terms={0:1}
            for s,u in zip(sc,pat):
                old = terms
                terms=old.copy()
                for a,b in old.items(): terms[a+s]=terms.get(a+s,0)+u*b
            assert bool(terms.get(len(S)))==truth(D,S)
            assert sum(terms.values()) in (0,2**len(sc))
            assert (sum(terms.values())==2**len(sc))==(set(pat)=={1})
    return 2**n-1

def check():
    rng = Random(7401)
    for n in (3,5,7,9,11):
        tested = ct = 0
        def sample():
            while True:
                yield rng.sample(range(n),n)
        for p in permutations(range(n)) if n<9 else sample():
            hits=bip(p)
            tested+=hits
            ct+=int(hits>0)
            if n>=9 and ct==10:break
        print("bip",n,ct,tested)
    for n in (3,5,7,9):
        F = [(2*i,2*i+1) for i in range(n)]
        G = [(2*i,(2*i-1)%(2*n)) for i in range(n)]
        tested=ct=nonb=0
        def sample():
            while True:
                seq=rng.sample(range(2*n),2*n)
                yield list(zip(seq[::2],seq[1::2]))
        for D in allmatch(list(range(2*n))) if n<=5 else sample():
            if not cycle(F+D) or not cycle(G+D): continue
            tested+=general(D,F,G)
            nonb+=any((u-v)%2==0 for u,v in D)
            ct+=1
            if n>=7 and ct==24:break
        print("all",n,ct,"non-bip",nonb,"subsets",tested)
if __name__=='__main__':check()
