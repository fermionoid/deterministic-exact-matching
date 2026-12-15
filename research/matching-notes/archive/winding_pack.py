"""Pack parallel shortest loops and disjoint squares on a lattice torus."""
from pillow_layers import winding,even
def solve(n,s,d):
    if not 0<=2*d<n:return None
    if not d%2:return even(n,s,d)
    q,p,u,v=winding(n,s)
    if d<q:return None
    k=n-2*d
    def label(x,y):
        return (u*x+v*y)%n
    if (k-1)*q<n:
        omit={label(i*q,0) for i in range(k)}
        assert len(omit)==k and omit=={label(0,-i*p) for i in range(k)}
        return set(range(n))-omit
    if k<q:raise NotImplementedError((n,s,q,p,d,k))
    turns=d//q
    if turns%2==0:turns-=1
    rem=d-turns*q
    # (r,-h) is in this oriented lattice, not just an integer vector of the right area.
    r,h=next((r,(n-p*r)//q) for r in range(q) if (n-p*r)%q==0 and label(r,-((n-p*r)//q))==0)
    def t(i):return i+2*((i*(p-q)+q)//(2*q))
    C=set()
    for i in range(q):
        for j in range(turns):
            C.update((label(i,t(i)+2*j),label(i+1,t(i)+2*j)))
    assert len(C)==2*q*turns
    assert rem%2==0
    if rem==0:return C
    a=[(t(i+r)+h-2*turns-t(i)-1)//2 for i in range(q)]
    assert min(a)>=0 and sum(a)==rem+(k-q)//2
    for sh in range(q):
        U=[(sh+2*i)%q for i in range(q//2)]
        if sum(a[i] for i in U)*2>=rem:break
    else:raise AssertionError
    for i in U:
        for j in range(a[i]):
            y=t(i)+2*turns+2*j
            C.update(label(i+b,y+c) for b in (0,1) for c in (0,1))
            rem-=2
            if rem==0:
                assert len(C)==2*d
                return C
    raise AssertionError
def valid(n,s,d,C):
    from math import gcd
    from operator import index
    if C is None:return False
    try:
        n,s,d=index(n),index(s),index(d)
        labels=[index(x) for x in C]
    except (TypeError,ValueError,OverflowError):return False
    if n<3 or n%2!=1 or gcd(s,n)!=1 or not 0<=2*d<n:return False
    C=set(labels)
    if len(C)!=2*d or len(C)!=len(labels) or not all(0<=x<n for x in C):return False
    pivot=next(i for i in range(n) if i not in C)
    for step in (1,s):
        run=0
        for i in range(1,n+1):
            if (pivot+step*i)%n in C:run+=1
            elif run%2:return False
            else:run=0
    return True
if __name__=='__main__':
    from math import gcd
    assert not valid(5,1,1,{5,6}) and not valid(5,1,2,[0,1,0,1])
    assert valid(5,1,1,iter([4,0])) and not valid(5,1,1,[0,1.1])
    cnt=left=0
    for n in range(3,126,2):
        for s in range(1,n):
            if gcd(n,s)>1:continue
            q,p,u,v=winding(n,s)
            for d in range(q,n//2+1,2):
                try:C=solve(n,s,d)
                except NotImplementedError:left+=1;continue
                assert valid(n,s,d,C),(n,s,d,q,p)
                cnt+=1
    print('odd witnesses',cnt,'remaining',left)
