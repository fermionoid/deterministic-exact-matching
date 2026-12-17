"""Independent explicit permutation and through-cycle certificates. Indices 0-based."""
from itertools import product
from collections import Counter

def instance(b):
    assert b%2==0
    L=11*b//2
    V=[[8*i+u for u in [1,2,3,4,5,7,0,6]] for i in range(b)]
    P=list(range(8*b,8*b+L));Q=list(range(8*b+L,8*b+2*L))
    Nat=list(range(19*b));Nat.insert(0,Nat.pop(-2))
    idx={x:i for i,x in enumerate(Nat)}
    V=[[idx[x] for x in row] for row in V]
    P,Q=[idx[x] for x in P],[idx[x] for x in Q]
    order=[R[i]for R in V for i in [1,5,0,2,6]]+P+[R[i] for R in V for i in [3,4,7]]+Q
    m=19*b
    assert sorted(order)==list(range(m))
    pi=[None]*m
    for x,y in zip(order,order[1:]+order[:1]):pi[x]=y
    assert pi[0]==m-1 and all(x not in (i,i-1) for i,x in enumerate(pi))
    return V,P,Q,pi
def check_perm(pi,D,sign=False):
    X=[i for i in range(len(pi)) if i not in D];Y=[pi[i] for i in X]
    assert all(x<=y<z for x,y,z in zip(X,sorted(Y),X[1:]+[len(pi)]))
    if not sign:return sum(Y)-sum(X)
    r={v:i for i,v in enumerate(sorted(Y))}
    seen=set();s=1
    for x in range(len(Y)):
        if x in seen:continue
        s=-s
        while x not in seen:seen.add(x);s=-s;x=r[Y[x]]
    return sum(Y)-sum(X),s

def inside(pi,V):
    T=[]
    for i,row in enumerate(V):
        adj=[[j for j,w in enumerate(row) if w-pi[v] in (0,1)] for v in row]
        assert adj==[[2,3],[5],[0,6],[4,7],[5,7],[0,1],[],[]]
        S=[]
        for t in [(0,1,2,5),(0,3,4,5)]:
            X={row[j]for j in t}
            S.append(X^{pi[j] for j in X})
        assert len(S[0])==2 and len(S[1])==4 and not S[0]&S[1]
        T.append(S)
    return T

def allmin(b):
    V,P,Q,pi=instance(b)
    T=inside(pi,V)
    S=set();hist=Counter()
    for bits in product((0,1),repeat=b):
        D={row[j] for v,row in zip(bits,V) for j in ((0,3,4,5) if v else (0,1,2,5))}
        ell,s=check_perm(pi,D,True)
        assert ell==2*b
        S.add(s*(-1)**sum(bits))
        hist[sum(bits)]+=s
        assert D^{pi[j]for j in D}==set.union(*(a[v]for a,v in zip(T,bits)))
    assert len(S)==1 and sum(hist.values())==0
    print('tested minima',b,len(pi),2**b,ell)

def fill(guard,n,protect=-1):
    # Skip nonadjacent internal indices, retaining both endpoints of one prescribed edge.
    # Always reserve the last 4 positions (the Q tail includes the natural cut).
    blocked={protect,protect+1}
    omitted=set()
    for i in range(1,len(guard)-4):
        if len(omitted)==len(guard)-n:break
        if i not in blocked and i-1 not in omitted:omitted.add(i)
    assert len(omitted)==len(guard)-n
    return [v for i,v in enumerate(guard) if i not in omitted]

def through(b):
    V,P,Q,pi=instance(b)
    inside(pi,V)
    assert b>=200
    def short(n):
        return 'ss'*(n//2)+'A'*(n%2)
    def make(form,guard,protect=-1):
        assert len(form)==b
        walk=[]
        for i,c in enumerate(form):
            if c=='s':mask=[6] if (len(form[:i])-len(form[:i].rstrip('s')))%2 else [1]
            else:mask={'A':[1,5,0,2,6],'B':[3,4,7],'X':[1,5,0,3,4,7],'Y':[3,4,5,0,2,6]}[c]
            walk.extend(V[i][j] for j in mask)
        assert b<=len(walk)<=b+28
        walk+=fill(guard,4*b-len(walk),protect)
        assert len(set(walk))==len(walk)==4*b
        return walk
    ordinary=set()
    def test(w):
        c=0
        for x,y in zip(w,w[1:]+w[:1]):
            assert y-pi[x] in (0,1)
            if y==pi[x]:ordinary.add(x)
            c+=y-pi[x]
        assert c>2*b and check_perm(pi,set(w))==c
    for j in range(1,b):
        if j<=b-2:test(make(short(j-1)+'AA'+short(b-2-j)+'X',Q))
        else:test(make('Y'+short(b-3)+'AA',P))
        if j==1:test(make('BBY'+short(b-3),P))
        elif j<=b-3:test(make(short(j-2)+'XBBY'+short(b-j-3)+'X',Q))
        else:test(make(short(j-2)+'X'+'B'*(b-j+1),Q))
    for i in range(len(P)-1):
        test(make('Y'+short(b-1),P,i))
        test(make(short(b-1)+'X',Q,i))
    assert ordinary==set(range(len(pi)))
    print('all Hamilton arcs on exact single cycles',b,len(pi),4*b,len(ordinary))
if __name__=='__main__':
    for b in (14,16):allmin(b)
    through(200)
