"""Smallest exceptional support at length twice affine rank. Optional z3."""
import itertools as it, sys
import z3 as z

def check(a,b,limit=30000):
    n=a+b
    v=range(n)
    bit={(i,j):z.Bool(f"x{i}y{j}") for i in v for j in v if i!=j}
    s=z.Solver()
    s.set(timeout=limit)
    for i in range(a):
        for j in range(a,n):
            s.add(bit[i,j]==bit[j,i])
    for i in range(n-1):
        s.add(z.Not(bit[i,n-1]))
    def fun(i,S):
        w=[bit[i,j] for j in S if j!=i]
        while len(w)>1:
            w.append(z.Xor(w.pop(),w.pop()))
        return w[0]
    row=[fun(i,v) for i in v]
    for i in v:
        if i+1<n-1 and i!=a-1:
            s.add(z.Implies(row[i+1],row[i]))
    s.add(z.PbEq([(x,1) for x in row],n//2))
    for t in range(4,n,2):
        for I in it.combinations(v,t):
            if sum(i<a for i in I)%2:
                s.add(z.Not(z.PbEq([(fun(i,I),1) for i in I],t//2)))
    r=s.check()
    print(a,b,r,flush=True)
    if r==z.sat:
        out=s.model()
        m=[[int(i!=j and z.is_true(out.eval(bit[i,j]))) for j in v] for i in v]
        for x in m: print("".join(map(str,x)),sum(x)%2)
        print(flush=True)
    return r

if __name__=='__main__':
    for N in (map(int,sys.argv[1:]) if sys.argv[1:] else range(6,16,2)):
        for B in range(1,N//2+1,2):
            check(N-B,B)
