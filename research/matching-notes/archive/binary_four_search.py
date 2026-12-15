"""Test the four-class case of balanced binary column sums with minimal support n."""
import z3 as z
from itertools import combinations
from sys import argv

def check(t,seconds=8):
    cl=sum(([j]*a for j,a in enumerate(t)),[])
    n=len(cl)
    # target = 01 in the quotient
    assert n%2==0 and ((t[0]+t[2])%2) and (t[2]+t[3])%2==0
    xs=[[z.Bool(f'x{i}_{j}') if j!=i else z.BoolVal(False) for j in range(n)] for i in range(n)]
    s=z.Solver()
    s.set(timeout=seconds*1000)
    for i in range(n):
        for j in range(i+1,n):
            if cl[i]^cl[j]==1:
                s.add(xs[i][j]==xs[j][i])
    # Switching by h_i+h_j on all arcs flips only all or no values.
    for i in range(1,n):
        s.add(z.Not(xs[i][0]))
    # A row may be flipped on j with g(label_j + label_i)=1 if g(01)=0.
    # It can also be flipped on every j if g(01)=1 (xor of all j not i is 1+label_i).
    for i in range(n):
        opts=[j for j in range(n) if not (cl[i]^cl[j])&1 and i!=j and j]
        if opts and (cl[0]^cl[i])&1:
            s.add(z.Not(xs[i][opts[0]]))
    def bits(I):
        vals=[]
        for i in I:
            w=[xs[i][j] for j in I if j!=i]
            while len(w)>1:
                w.append(z.Xor(w.pop(),w.pop()))
            vals.append(w[0])
        return vals
    v=bits(range(n))
    for i in range(1,n-1):
        if cl[i]==cl[i+1]:
            s.add(z.Implies(v[i+1],v[i]))
    s.add(z.PbEq([(u,1) for u in v],n//2))
    for r in range(4,n,2):
        for I in combinations(range(n),r):
            if sum(cl[i]&1 for i in I)%2==0 or sum(cl[i]>>1 for i in I)%2:
                continue
            s.add(z.Not(z.PbEq([(u,1) for u in bits(I)],r//2)))
    ans=s.check()
    print(t,ans,flush=True)
    if ans==z.sat:
        M=s.model()
        for row in xs:
            print("".join(str(int(z.is_true(M.eval(b,model_completion=True)))) for b in row))
        print(flush=True)
        return True

def cases(n):
    for c in range(2,n-1,2):
        for d in range(0,min(c,n-c-2)+1,2):
            for b in range(1,(n-c-d)//2+1,2):
                a=n-b-c-d
                yield a,b,c,d

if __name__=='__main__':
    for n in map(int,argv[1:]):
        for t in cases(n):
            if check(t): break
