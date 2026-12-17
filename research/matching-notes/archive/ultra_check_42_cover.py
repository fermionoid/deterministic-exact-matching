"""Solve the stronger sufficient condition using exact double covers."""
from functools import lru_cache
import sys

def double_basis(n,groups):
    full=(1<<(2*n))-1
    lists=[[x for x in groups if x>>i&1] for i in range(2*n)]
    @lru_cache(None)
    def cover(S,T):
        if T==full:return ()
        K=full^T
        k=K&-K
        for v in lists[k.bit_length()-1]:
            if v&T:continue
            z=cover(S|v,T|(v&S))
            if z is not None:return (v,)+z
        return None
    piv={}
    cert=[]
    def reduce(v,bits=0):
        while v:
            j=v.bit_length()-1
            if j not in piv:break
            w,p=piv[j]
            v^=w
            bits^=p
        return v,bits
    for x in groups:
        if not reduce(x)[0]:continue
        rem=cover(x,0)
        if rem is None:continue
        for y in (x,)+rem:
            v,u=reduce(y)
            if v:
                piv[v.bit_length()-1]=(v,u^(1<<len(cert)))
                cert.append((y,(x,)+rem))
        v,b=reduce(full)
        if not v:
            return [c for i,c in enumerate(cert) if b>>i&1]
    return None

def test(path):
    count=fail=0
    for line in open(path):
        if not line.startswith(('hole ','zero ')):continue
        n=int(line.split()[1][2:])
        V=list(map(int,line.split(' real ')[1].split()))
        res=double_basis(n,V)
        if res is None:
            print('failed',line,flush=True)
            fail+=1
        else:
            assert __import__('functools').reduce(int.__xor__,(x for x,c in res))==(1<<(2*n))-1
            for x,c in res:
                assert x in c and all(sum(g>>i&1 for g in c)==2 for i in range(2*n))
            if not count: print('first certificate',res)
        count+=1
    print('cases',count,'unresolved',fail)
if __name__=='__main__':
    for p in sys.argv[1:]:test(p)
