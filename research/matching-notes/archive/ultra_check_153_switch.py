"""Search for complementary full matching pairs on homogeneous signed tracks."""
from itertools import combinations,product
from collections import Counter
from functools import lru_cache
def merges(h):
    return [''.join('0' if i in c else '1' for i in range(2*h)) for c in combinations(range(2*h),h)]
def orders(n,T,h=2):
    words=[]
    for i in range(n):
        Y=[j for j in range(n) if j!=i]
        I={(j,k):k for j in Y for k in range(h)}
        for x,y in combinations(Y,2):
            W=T[int(x<i)+int(y<i)]
            a=b=0
            for v in W:
                if v=='0':
                    I[x,a]+=b
                    a+=1
                else:
                    I[y,b]+=a
                    b+=1
        if len(set(I.values()))!=len(I):return
        words.append(sorted(I,key=I.get))
    return words

def sysmat(W,rev,sgn,kappa,h=2):
    n=len(W)
    p=h*(n-1)
    seq=[{v:p*i+j for j,v in enumerate(w)} for i,w in enumerate(W)]
    eq=[];rhs=1<<(p*n)
    tag=0
    for i,j in combinations(range(n),2):
        for a in range(h):
            b=h-a-1 if rev else a
            left1=1<<seq[i][j,a];left0=1<<(p*i+(seq[i][j,a]+p-1)%p)
            right1=1<<seq[j][i,b];right0=1<<(p*j+(seq[j][i,b]+p-1)%p)
            if sgn>>a&1:right1,right0=right0,right1
            eq+=[left0^right0^rhs,left1^right1^rhs]
            if kappa>>a&1:tag^=left1^left0
    for i in range(n):tag^=1<<(p*i+p-1)
    return eq+[tag],rhs
def lin(system):
    rows,rhs=system
    piv={}
    for row in rows:
        while row and row!=rhs:
            b=row&-row
            if b not in piv:
                piv[b]=row
                break
            row^=piv[b]
        if row==rhs:return None
    y=rhs
    for b in sorted(piv,reverse=True):
        if (y&piv[b]).bit_count()&1:y|=b
    return y^rhs
def sweep(ms):
    H=merges(2)
    typ=Counter();failed=[]
    for T in product(H,repeat=3):
        W={m:orders(m,T) for m in ms}
        if not W[max(ms)]:continue
        for rev,sgn,kappa in product(range(2),range(4),range(4)):
            good=0
            for m in ms:
                u=lin(sysmat(W[m],rev,sgn,kappa))
                if u is not None:
                    good=m;break
            typ[good]+=1
            if not good:failed.append((T,rev,sgn,kappa))
    print(typ)
    print(Counter((s,k)for _,_,s,k in failed))
    for f in failed[:10]:print(f)
    return failed
if __name__=='__main__':sweep([4,6,8,10,12])
