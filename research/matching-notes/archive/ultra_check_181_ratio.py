"""Independent exact checks for the balanced four-letter replacement. Python 3.11."""
from collections import Counter
from itertools import combinations,product,permutations
from math import factorial

def sizes(h):
    assert h>0 and h%2
    n=1<<h
    B=2*(2*n-1); v=n*B; e=3*n*n-n; g=2*(e+2*v-1)
    L=4*v+1; D=2*n*(h+1); d=L*v+2*v+2*D
    F=2*d+3; J=v*(L-1)+g
    N=L*v+g+J*F
    return n,B,v,e,g,L,D,d,F,J,N,N+4*v

def paths(h):
    n=1<<h
    first=[];last=[]
    for i in range(n):
        for a in range(h):
            Z=first if a%2==0 else last
            for p in range(1<<a,2<<a):
                for t in (0,1):
                    Z.append(tuple((i,t,x) for x in (2*p,p,2*p+1)))
    for i in range(n):
        for j in range(n):
            last.append(((j,1,n+i),(i,0,n+j)))
    for i in range(n):
        last.append(((i,0,1),(i,1,1)))
    return first,last

def order(h):
    first,last=paths(h)
    V=[x for P in first for x in P]
    assert len(set(V))==len(V)==sizes(h)[2]
    assert sorted(V)==sorted(x for P in last for x in P)
    assert len(last)+len(first)==sizes(h)[3]
    return V

def middle(h):
    n,B,v,*_=sizes(h)
    V=order(h)
    for i in range(n):
        yield from reversed(V[B*i:B*(i+1)])

def core(h):
    # A symbol is (original vertex, local name). 0 and 1 are chain endpoints.
    first,last=paths(h)
    for P in first:yield [(x,c) for x in P for c in 'a0c']
    for x in middle(h):
        yield [(x,c) for c in 'dc']
        yield [(x,c) for c in 'ab']
    for P in last:yield [(x,c) for x in P for c in 'b1d']

def actual(h):
    """Literal integer stream, 1-based first-occurrence numbering. Huge for h>1."""
    n,B,v,e,g,L,D,d,F,J,N,m=sizes(h)
    V=order(h)
    ids={}
    count=0
    def guard():
        nonlocal count
        for r in range(F):
            for k in [r,(r-1)%F]:
                yield count+(1 if k==0 else 2 if k==F-1 else k+2)
        count+=F
    for x in V:
        count+=1
        prev=count
        ids[x,'0']=prev
        for j in range(L-1):
            yield prev
            count+=1
            prev=count
            yield prev
            if j==L-2:ids[x,'1']=prev
            yield from guard()
    for a in range(g):
        count+=1;ids['s',a]=count;yield count
        yield from guard()
    assert count==N
    for u,P in enumerate(core(h)):
        if u:
            yield ids['s',2*u-2];yield ids['s',2*u-1]
        for key in P:
            if key not in ids:count+=1;ids[key]=count
            yield ids[key]
    assert count==m

def check_ids(h):
    n,B,v,e,g,L,D,d,F,J,N,m=sizes(h)
    V=order(h)
    ids={};u=N
    for path in core(h):
        for x,c in path:
            if c in '01':continue
            if (x,c) not in ids:u+=1;ids[x,c]=u
    assert u==m
    for r,x in enumerate(V):
        i,k=divmod(r,B)
        assert x[0]==i
        A=N+1+2*r
        Y=N+2*v+1+2*(i*B+B-1-k)
        assert [ids[x,c] for c in 'acdb']==[A,A+1,Y,Y+1]
        assert A+Y+1==2*N+2*v+2*B+1+4*i*B
    return ids

def crossing(seq):
    mask=0;sign=1;num={}
    for x in seq:
        k=num.setdefault(x,len(num))
        if mask>>k&1 and (mask>>(k+1)).bit_count()%2:sign=-sign
        mask^=1<<k
    assert not mask
    return sign

def good(path,keep):
    count=0
    for x in path:
        if x in keep:
            if count%2:return False
            count=0
        else:count+=1
    return not count%2

def route(h,p):
    n=1<<h
    D=set()
    for i,j in enumerate(p):
        for k in range(h+1):
            D.add((i,0,(n+j)>>k));D.add((j,1,(n+i)>>k))
    return D

def psgn(p):
    return (-1)**sum(x>y for j,x in enumerate(p) for y in p[j+1:])

def h1():
    h=1
    n,B,v,e,g,L,D,d,F,J,N,m=sizes(h)
    # Expand even the guards and verify multiplicity and first appearances.
    count=bytearray(m+1);m0=0;l=0;prev=0;tail=[]
    for x in actual(h):
        if not count[x]:m0+=1;assert x==m0
        assert x!=prev
        count[x]+=1
        if l>=2*F*J+2*(L-1)*v+g:tail.append(x)
        prev=x;l+=1
    assert m0==m and l==2*m and count.count(2)==m
    ids=check_ids(h)
    V=order(h);P=list(core(h))
    perms={frozenset(route(h,p)):p for p in permutations(range(n))}
    # Check numeric expansion against the predicted formula in three prime fields.
    primes=[(1000000007,17,29,31),(1000000009,7,19,37),(998244353,2,13,71)]
    total=[0]*len(primes);pref=[0]*len(primes)
    ratios=set();hits=0
    for active in combinations(V,D):
        free=[x for x in V if x not in active]
        for state in product([0,1],repeat=len(free)):
            kept={(x,c) for x,s in zip(free,state) for c in ('dc' if s else 'ab')}
            if not all(good(path,kept) for path in P):continue
            hits+=1
            p=perms[frozenset(active)]
            phase=crossing([key for path in P for key in path if key in kept])
            ratios.add(phase*psgn(p)*(-1)**sum(state))
            kept_ids={ids[key] for key in kept}
            assert phase==crossing(x for x in tail if x in kept_ids)
            for j,(p0,q,z,w) in enumerate(primes):
                term=phase
                for k in ids.values():
                    term=term*(1-(z if k in kept_ids else w)*pow(q,k,p0))%p0
                total[j]=(total[j]+term)%p0
    assert hits==2**(v-D)*factorial(n) and len(ratios)==1
    for j,(p0,q,z,w) in enumerate(primes):
        for p in permutations(range(n)):
            A=route(h,p)
            term=psgn(p)*next(iter(ratios))
            for x in V:
                a,c,d1,b=[pow(q,ids[x,k],p0) for k in 'acdb']
                if x in A:
                    for b1 in [a,b,c,d1]:term=term*(1-w*b1)%p0
                else:term=term*(c+d1-a-b)*(z-w)*(1-a*b*z*w)%p0
            pref[j]=(pref[j]+term)%p0
    assert total==pref
    print('h=1 full positions',l,'solutions after forcing',hits,'ratios',ratios,'checks',total)

def h3():
    h=3
    V=order(h)
    P,Q=paths(h);hits=0;ratios=set()
    for p in permutations(range(8)):
        A=route(h,p);keep=set(V)-A
        assert all(good(row,keep) for row in P+Q)
        phase=crossing([x for path in P+Q for x in path if x in keep])
        ratios.add(phase*psgn(p));hits+=1
    assert len(ratios)==1
    print('h=3 all routes',hits,'ratios',ratios)

if __name__=='__main__':
    h1()
    h3()
    for h in [9,11]:
        n,B,v,e,g,L,D,d,F,J,N,m=sizes(h)
        print('h n B v e g L D d F J N m',sizes(h))
        print('rank bounds',(2*h+1)**2,(4*h+1)**2)
        if h==9:
            # check all roles of selected tree copies without materializing the full word
            for i in (0,1,n//2,n-1):
                for k in range(B):
                    a=N+1+2*(i*B+k)
                    b=N+2*v+2+2*(i*B+B-1-k)
                    assert a+b==2*N+2*v+2*B+1+4*i*B
                    assert b-1-a==2*v+2*B-2-4*k


def bip_data(h):
    """Parity-adjusted gaps, no change to the number of separators."""
    n,B,v,e,g,L,D,d,F,J,N,m=sizes(h)
    P,Q=paths(h)
    early={x:(0 if x[1]==0 else 1)^(j%2) for row in P for j,x in enumerate(row)}
    # 0 denotes odd, 1 even. Each root or leaf linking path starts with input.
    starts=[r[0][1] for r in P]
    for x in middle(h):starts.extend([early[x],1-early[x]])
    starts.extend(0 if len(row)==2 else row[0][1] for row in Q)
    C=list(core(h))
    assert starts[0]==0 and starts[-1]==0 and len(C)==len(starts)
    need=[(starts[j+1]-starts[j]-len(C[j]))%2 for j in range(len(C)-1)]
    assert sum(need)%2==0
    r=sum(need)//2
    gaps=[]
    for a in need:
        gaps.append(2 if not a else (1 if r>0 else 3))
        r-=a
    assert sum(gaps)==g
    S=[]
    for i,k in enumerate(gaps):
        for j in range(k):
            S.append((starts[i]+len(C[i])+j)%2)
    assert S.count(0)==S.count(1)==g//2
    # Prefix singleton positions alternate starting odd; use the opposite phase.
    odd=[i for i,s in enumerate(S) if s==1]
    even=[i for i,s in enumerate(S) if s==0]
    anchors=[i for pair in zip(odd,even) for i in pair]
    return early,C,gaps,anchors

def bip_actual(h):
    n,B,v,e,g,L,D,d,F,J,N,m=sizes(h)
    early,C,gaps,anchors=bip_data(h)
    ids={};count=0
    def guard():
        nonlocal count
        for r in range(F):
            yield count+(1 if r==0 else 2 if r==F-1 else r+2)
            k=(r-1)%F
            yield count+(1 if k==0 else 2 if k==F-1 else k+2)
        count+=F
    for par in (0,1):
        if par:
            count+=1;ids['s',anchors[0]]=count;yield count
            yield from guard()
        for x in early:
            if early[x]!=par:continue
            count+=1;prev=count;ids[x,'0']=prev
            for j in range(L-1):
                yield prev
                count+=1;prev=count;yield prev
                if j==L-2:ids[x,'1']=prev
                yield from guard()
    for i in anchors[1:]:
        count+=1;ids['s',i]=count;yield count
        yield from guard()
    assert count==N
    cursor=0
    for i,P in enumerate(C):
        for key in P:
            if key not in ids:count+=1;ids[key]=count
            yield ids[key]
        if i<len(gaps):
            for _ in range(gaps[i]):
                yield ids['s',cursor];cursor+=1
    assert cursor==g and count==m

def check_bip():
    h=1
    n,B,v,e,g,L,D,d,F,J,N,m=sizes(h)
    count=bytearray(m+1);last=0;size=0
    ids=check_ids(h)
    start=2*(L-1)*v+g+2*J*F
    tail=[]
    for i,x in enumerate(bip_actual(h)):
        assert x!=last
        if not count[x]:size+=1;assert size==x
        count[x]+=1<<(i%2)
        if i>=start:tail.append(x)
        last=x
    assert i+1==2*m and size==m and count.count(3)==m
    early,C,gaps,anchors=bip_data(h)
    sym=[('s',i) for i in anchors];k=0
    for i,P in enumerate(C):
        sym.extend(P)
        if i<len(gaps):
            for _ in range(gaps[i]):
                sym.append(('s',k));k+=1
    for key,u in zip(sym[g:],tail):
        if key in ids:assert ids[key]==u
    ratios=set()
    for p in permutations(range(n)):
        free=[x for x in early if x not in route(h,p)]
        for bits in product([0,1],repeat=len(free)):
            kept={(x,c) for x,r in zip(free,bits) for c in ('dc' if r else 'ab')}
            assert all(good(row,kept) for row in C)
            ratios.add(crossing([x for x in sym if x[0]=='s' or x in kept])*psgn(p)*(-1)**sum(bits))
    assert len(ratios)==1
    print('h=1 bipartite full positions',2*m,'gap sizes',Counter(gaps),'ratios with separators',ratios)

if __name__=='__main__':
    check_bip()
