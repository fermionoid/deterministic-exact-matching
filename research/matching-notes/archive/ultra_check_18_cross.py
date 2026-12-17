"""Cross-check with inclusion-exclusion and polynomial packing. No solver imports."""
from pathlib import Path
from fractions import Fraction
from math import gcd

if not __debug__:
    raise RuntimeError('Run without -O: certificate checks use assertions')

ROOT=Path(__file__).resolve().parent


def ryser(m,s,L=(),R=()):
    # Local indices for both parts. Base greater than every permanent coefficient.
    left=[i for i in range(m) if i not in L]
    right=[j for j in range(m) if j not in R]
    n=len(left)
    assert len(right)==n
    radix=4**n+1
    masks=[]
    for i in left:
        blue=sum(1<<p for p,j in enumerate(right) if (j-i)%m in (0,2))
        red=sum(1<<p for p,j in enumerate(right) if (j-i)%m in (1,s))
        masks.append((blue,red))
    count=bytearray(bin(v).count('1') for v in range(1<<n))
    total=0
    for S,j in enumerate(count):
        v=(-1)**(n-j)
        for a,b in masks:
            v*=count[S&a]+radix*count[S&b]
            if not v:
                break
        total+=v
    ans=[]
    for _ in range(n+1):
        total,c=divmod(total,radix)
        ans.append(c)
    assert total==0 and sum(ans)<=4**n
    return ans


def images(U,m):
    left=tuple(v for v in U if v<m)
    right=tuple(v-m for v in U if v>=m)
    def group(t):
        L=sorted((v+t)%m for v in left)
        R=sorted(m+(v+t)%m for v in right)
        return tuple(L+R)
    def reverse(t):
        L=sorted((t-v)%m for v in right)
        R=sorted(m+(t-v)%m for v in left)
        return tuple(L+R)
    return {f(t) for t in range(m) for f in (group,reverse)}


def run(m,s,file):
    rows=(ROOT/file).read_text(encoding='ascii').strip().splitlines()
    den=int(rows.pop(0).split()[1]) if m==16 else 10**33
    raw={}
    for line in rows:
        A,t,w=line.split()
        U=tuple(map(int,A.split(','))) if A!='-' else ()
        assert 0<=int(t)<=m-len(U)//2 and int(w)>0
        assert int(t) not in raw.setdefault(U,{})
        raw[U][int(t)]=int(w)
    peak=max(v for row in raw.values() for v in row.values())
    B=4*m*peak+1
    packed={}
    roots={}
    pairs={}
    by_size={}
    for U,terms in raw.items():
        orb=images(U,m)
        assert U==min(orb)
        code=sum(w*B**t for t,w in terms.items())
        deriv=sum(t*w*B**t for t,w in terms.items())
        for A in orb:
            assert A not in packed
            packed[A]=(code,deriv)
            by_size[len(A)]=by_size.get(len(A),0)+1
            if len(A)==2:
                pairs[A]=terms
            if not A:
                roots=terms
    E=[(i,m+j,(j-i)%m%2) for i in range(m) for j in range(m) if (j-i)%m in (0,1,2,s)]
    assert len(E)==4*m
    sides=range(2*m)
    count=0
    nonedge=0
    for U in [()]+[(i,m+j) for i in range(m) for j in range(m)]:
        target,deriv=packed.get(U,(0,0))
        test=[0]*(2*m)
        red=0
        blue=0
        for i,j,c in E:
            if i in U or j in U:
                continue
            W=tuple(sorted(U+(i,j)))
            z=packed.get(W,(0,0))[0]
            test[i]+=B**c*z
            test[j]+=B**c*z
            if c:
                red+=B*z
            else:
                blue+=z
        assert all(test[i]==target for i in sides if i not in U)
        assert red==deriv and blue==(m-len(U)//2)*target-deriv
        count+=2*m-len(U)+1
        if U and all(U!=(i,j) for i,j,_ in E):
            nonedge+=1
    assert nonedge==m*(m-4)
    print('m',m,'base bits',B.bit_length(),'decoded rows',by_size,'poly eq',count,'nonedge pairs',nonedge,flush=True)
    A=ryser(m,s)
    print('Ryser',m,A,sum(A),flush=True)
    assert A==([4,0,256,0,2176,0,5888,0,7280,0,4864,0,1792,0,256,0,16] if m==16
               else [4,0,324,0,3276,0,10764,0,19404,0,19836,0,12228,0,4356,0,864,0,64])
    root=[Fraction(roots.get(t,0),den)+(0 if m==16 else A[t]) for t in range(m+1)]
    assert root[0]==A[0] and root[-1]==A[-1]
    assert root[m//2]==0 if m==16 else root[m//2]>1
    print('root target',root[m//2],'alternative total',sum(root),flush=True)
    W=(4,7) if m==16 else (4,5)
    U=(0,1,m+W[0],m+W[1])
    assert not any(i in U and j in U for i,j,_ in E)
    assert U not in packed
    free=ryser(m,s,(0,1),W)
    assert free==([1,0,28,0,128,0,208,0,236,0,120,0,16,0,0] if m==16 else [1,0,45,0,199,0,478,0,595,0,348,0,81,0,0,0,0])
    print('no internal edge',U,free,flush=True)
    U=(0,m+3)
    row=ryser(m,s,(0,),(3,))
    assert row==([0,16,0,264,0,1088,0,1608,0,1200,0,448,0,64,0,0] if m==16 else [0,18,0,364,0,1694,0,3592,0,4090,0,2544,0,758,0,72,0,0])
    assert U in pairs and all(U!=(i,j) for i,j,_ in E)
    alt=[Fraction(pairs[U].get(t,0),den)+(0 if m==16 else row[t]) for t in range(m)]
    lo=min(t for t,a in enumerate(row) if a)
    hi=max(t for t,a in enumerate(row) if a)
    assert alt[lo]==row[lo] and alt[hi]==row[hi]
    print('nonedge pair',U,'truth',row,'changed',[(t,row[t],str(a)) for t,a in enumerate(alt) if a!=row[t]],flush=True)
    print('aggregate denominator check',gcd(den,*(w for row in raw.values() for w in row.values())))


if __name__=='__main__':
    run(16,5,'hole_count_missing.txt')
    run(18,7,'hole_count_extra.txt')
