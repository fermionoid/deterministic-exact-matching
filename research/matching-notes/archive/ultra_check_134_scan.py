from math import gcd

def gg(n,s):
    # For a given odd b there is one odd representative of +sb or -sb in [1,n].
    best=n
    for b in range(1,n+1,2):
        x=b*s%n
        a=x if x%2 else n-x
        best=min(best,max(a,b))
    return best

def masks(n,d):
    def paths(i,j,r,u):
        if not r:
            yield u
            return
        for a in range(i,j-2*r+1):
            yield from paths(a+2,j,r-1,u|(3<<a))
    yield from paths(0,n,d,0)
    if d:yield from paths(1,n-1,d-1,1|(1<<(n-1)))
def trans(m,n,s):
    return sum(1<<(i*s%n) for i in range(n) if m>>i&1)
def ids(m):
    return [i for i in range(m.bit_length()) if m>>i&1]
def main(nmax):
    cases=0;best=0;seen=set();first=set()
    for n in range(3,nmax+1,2):
        A=[set(masks(n,d)) for d in range((n+1)//2)]
        for s in range(1,(n+1)//2):
            if gcd(n,s)>1:continue
            inv=pow(s,-1,n)
            if s>min(inv,n-inv):continue
            g=gg(n,s)
            assert g==min(max(a,b) for a in range(1,n+1,2) for b in range(1,n+1,2)
                          if (a-s*b)%n==0 or (a+s*b)%n==0)
            if 3*g>n+2: print('bound fails:',n,s,g)
            assert 3*g<=n+4,(n,s,g)
            sol=[]
            for d,aa in enumerate(A):
                ss={x for x in aa if trans(x,n,inv) in aa}
                sol.append(ss)
                assert bool(ss)==(d%2==0 or d>=g),(n,s,g,d)
                cases+=1
                if d<2 or (d%2 and d<g+2) or not ss: continue
                lower=sol[d-2]
                # Rotation allows imposing 0 in the deletion set.
                for x in sorted(ss):
                    if not x&1:continue
                    if any(y&x==y for y in lower):continue
                    cost,y=min(((y&~x).bit_count(),y) for y in lower)
                    if d%2 not in first:
                        from collections import Counter
                        print('first failure for parity',d%2,'source / target counts',len(ss),len(lower),
                              'distance counts',sorted(Counter((v&~x).bit_count() for v in lower).items()))
                        first.add(d%2)
                    if cost>best or d%2 not in seen:
                        print('n,s,g,d,cost',n,s,g,d,cost,'deleted',ids(x),'new deleted',ids(y),flush=True)
                        best=max(cost,best);seen.add(d%2)
        print('nmax,cases',n,cases,flush=True)
if __name__=='__main__':
    import sys
    main(int(sys.argv[1]) if len(sys.argv)>1 else 25)

