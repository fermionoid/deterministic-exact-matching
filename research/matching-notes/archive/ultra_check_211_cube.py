"""Exact F3, F4 and order-three tests; all positions numbered from zero."""
from itertools import permutations, combinations
from math import prod
def act(p,x):
    n=len(p)
    b=[0]*n
    for i,j in enumerate(p):b[j]=x[i-1]+x[i]
    # alternating sum on the ring, then recurrence.
    a=sum(b[(-i)%n]*(-1)**i for i in range(n))
    assert a%2==0
    y=[a//2]
    for v in b[1:]:y.append(v-y[-1])
    assert y[-1]+y[0]==b[0]
    return tuple(y)

def tests(p):
    n=len(p)
    I=range(n)
    rows=list(zip(*(act(p,[int(i==j) for j in I]) for i in I)))
    # Reconstruct the adjacent pairs from shuffled, unordered ternary hyperplanes.
    nr=[]
    for j,row in enumerate(reversed(rows)):
        a=[((-1)**j*u)%3 for u in row]
        b=sum(a)%3
        assert b in (1,2)
        nr.append([((u*b+1)%3)-1 for u in a])
    for i in I:
        want=tuple(int(j in ((i-1)%n,i)) for j in I)
        assert sum(tuple(a+b for a,b in zip(r,s))==want for r,s in combinations(nr,2))==1
    count=[0]*(n+1)
    for mask in range(1<<n):
        x=tuple(mask>>i&1 for i in I)
        y=act(p,x)
        valid=all(t in (0,1) for t in y)
        signs=[1-2*t for t in x]
        ms=[sum(a*b for a,b in zip(row,signs)) for row in rows]
        assert prod(ms)%3==(((-1)**sum(x)) if valid else 0)%3
        assert prod((1+t)*(2-t) for t in y)==valid*(1<<n)
        # F4 as pair of F2 coefficients of 1,omega.
        z=[sum(a*b for a,b in zip(row,x))%2 for row in rows]
        assert all(((1+x[i]+z[j])%2,(x[i-1]+x[i])%2)!=(0,0) for i,j in enumerate(p))==valid
        count[sum(x)]+=valid
    return count

def turns(V):
    if not V:
        yield {}
        return
    a=V[0]
    for b,c in permutations(V[1:],2):
        for sub in turns([i for i in V if i not in {a,b,c}]):
            yield {**sub,a:b,b:c,c:a}

def disjoint(p):
    n=len(p)
    return all((p[i]-p[i-1])%n not in (1,n-1) for i in range(n))

def good(p,d):
    n=len(p);ans={}
    for S in combinations(range(n),d):
        y=act(p,tuple(int(i in S) for i in range(n)))
        if set(y)<={0,1}:ans[S]=tuple(i for i,v in enumerate(y) if v)
    return ans

def double(p,d):
    G=good(p,d)
    inv=tuple(p.index(i) for i in range(len(p)))
    H=good(inv,d)
    assert H=={y:x for x,y in G.items()}
    return G,G.keys()&H.keys()

def demo():
    for n in (3,5,7):
        cnt=0
        for p in permutations(range(n)):
            tests(p);cnt+=2**n
        print("all field tests D, inputs",n,cnt)
    n=9;stats=[[0,0] for _ in range(4)];cnt=0
    for a in turns(list(range(n))):
        p=tuple(a[i] for i in range(n))
        if not disjoint(p):continue
        cnt+=1
        for d in range(1,5):
            G,both=double(p,d)
            stats[d-1][0]+=bool(G)
            stats[d-1][1]+=bool(both)
    print('D=9, permutations, [yes, simultaneous] by d',cnt,stats)
    p=(1,4,8,6,0,2,7,3,5)
    print('p',p,'all_d',tests(p),'G and simultaneous',double(p,2))
    for S in [(1,6),(3,8),(0,1)]:
        x=tuple(int(i in S) for i in range(9))
        print(S,'forward',act(p,x),'backward',act(p,act(p,x)))
    for t in (4,7,10,13):
        n=t*t+t+1
        p=tuple((i*t+1)%n for i in range(n))
        assert disjoint(p) and all(i!=j and p[p[j]]==i for i,j in enumerate(p))
        G,both=double(p,2)
        assert G and not both
        print("affine t,D,#forward",t,n,len(G))
if __name__=="__main__":demo()
