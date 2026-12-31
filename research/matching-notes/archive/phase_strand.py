"""Local projections to two phases of a contact strand."""
from itertools import combinations, product
from functools import lru_cache
from strand import track_orders
import z3 as z

def sols(n,bits,qbits,reps,reduce=True):
    # reps[i] is whether Q is reversed for i passing a larger j
    P,Q=track_orders(n,bits),track_orders(n,qbits)
    if not isinstance(reps,list):reps=[reps]*n
    pairs=list(combinations(range(n),2))
    m=len(pairs)
    r=1+n+4*m
    adj=[[None]*n for _ in range(n)]
    for k,(i,j) in enumerate(pairs):
        adj[i][j]=k
        adj[j][i]=k
    # (L,R, arms mask, nonzero coefficient pairs)
    choices=[]
    for i in range(n):
        part=[[],[]]
        for q,seq in enumerate((P[i],Q[i])):
            for path in product((0,1),repeat=n-q):
                if q:
                    path=path[-1:]+path
                    l=t=1
                else:l,t=path[0],path[-1]
                mask=0
                coeff=[]
                for j,x,y in zip(seq,path,path[1:]):
                    k=adj[i][j]
                    sign=(j<i) ^ (q and j>i and reps[i])
                    mask|=x<<(2*k+sign) | y<<(2*k+1-sign)
                    if x!=y:coeff.append((1+n+2*m*q+2*k+(j<i),x-y))
                if path[-1]:coeff.append((1+i,1))
                if not q or not mask or len(coeff)>1:
                    part[l].append((t,mask,tuple(coeff)))
        choices.append(part)
    def gen(i,ports,first,curr,row):
        if i==n:
            if first==curr and not (ports^(ports>>1))&((4**m-1)//3):
                yield row
            return
        # all contacts to previously chosen strands must be covered after this step
        e=sum(4**adj[i][j] for j in range(i))
        for t,mask,coeff in choices[i][curr]:
            if mask&ports:continue
            b=ports|mask
            if (b^(b>>1))&e:continue
            yield from gen(i+1,b,first,t,row+coeff)
    for first in (0,1):
        yield from gen(0,0,first,first,((0,1),) if first else ())

def check(rows,n,report=False):
    a,p={},{}
    s=z.Solver()
    def A(i):
        if i not in a:a[i]=z.Real('a%d'%i)
        return a[i]
    def L(i):
        if i not in p:p[i]=z.Bool('p%d'%i)
        return p[i]
    s.add(A(0)>0,L(0))
    for i in range(n):s.add(A(i+1)<0,L(i+1))
    for k,row in enumerate(rows):
        if not row or row==((0,1),):continue
        v=sum(A(i)*x for i,x in row)
        f=L(row[0][0])
        for i,_ in row[1:]:f=z.Xor(f,L(i))
        cond=z.And(v>0,z.Implies(f,v>A(0)))
        if report:s.assert_and_track(cond,'r%d'%k)
        else:s.add(cond)
    status=s.check()
    if report:
        if status==z.unsat:
            for tag in s.unsat_core():print(rows[int(str(tag)[1:])])
        elif status==z.sat:
            M=s.model()
            for i in sorted(a):print(i,M[A(i)],int(z.is_true(M[L(i)])))
    return status

if __name__=="__main__":
    import sys
    for n in map(int,sys.argv[1:]):
        for b in [1,2,3,7]:
            for q,r in product(range(4),range(2)):
                S=list(sols(n,b,q,r))
                status=check(S,n)
                print(n,b,q,r,len(S),status,flush=True)
