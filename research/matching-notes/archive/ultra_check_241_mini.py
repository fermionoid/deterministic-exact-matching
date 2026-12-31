"""Finite stress tests for response_lift.md. Nothing numerical or probabilistic."""
from itertools import combinations
from functools import lru_cache

def check():
    # Four inside vertices, two terminals. Vertex 6 is the single artificial left end.
    F=((0,1),(2,3))
    more=tuple(e for e in combinations(range(6),2) if e not in F and e!=(4,5))
    U=15
    actions=(3,12,16,32)
    ways=[0,0,0]
    delicate=0
    twodet=0
    for A in range(1<<len(more)):
        E=F+tuple(e for j,e in enumerate(more) if A>>j&1)
        g=[[] for _ in range(7)]
        for j,(i,k) in enumerate(E):
            g[i].append((k,1<<j))
            g[k].append((i,1<<j))
        @lru_cache(None)
        def pf(mask):
            if not mask:return [(0,1)]
            i=(mask&-mask).bit_length()-1
            other=mask^(1<<i)
            ans=[]
            for k,b in g[i]:
                if (other>>k)&1:
                    s=(-1)**((other&((1<<k)-1)).bit_count())
                    for y,c in pf(other^(1<<k)):ans.append((y|b,c*s))
            return ans
        # For one added end connected to an internal v and terminal x,
        # the numerator is Pf((U-v)+x) up to a factor depending on v only.
        def row(v,deleted):
            if deleted>>v&1:return ([],[])
            if v>=4:return (pf(U&~deleted),[]) if v==4 else ([],pf(U&~deleted))
            return tuple([] if deleted>>x&1 else pf((U^(1<<v) | 1<<x)&~deleted) for x in (4,5))
        def rank_two(a,b):
            nonlocal twodet
            twodet+=1
            d={}
            for j in range(2):
                for u,p in a[j]:
                    for v,q in b[1-j]:
                        key=(u|v,u&v)
                        d[key]=d.get(key,0)+(-1)**j*p*q
            return any(d.values())
        rows=[row(i,0) for i in range(6)]
        def nullmask(delmask):
            return sum(1<<i for i in range(6) if not any(row(i,delmask)))
        N0=nullmask(0)
        N1=[nullmask(b) for b in actions]
        independent=[(1<<i)|(1<<j) for i,j in combinations(range(6),2) if rank_two(rows[i],rows[j])]
        for Z in range(64):
            d=0 if not Z&~N0 else 2 if any((z&Z)==z for z in independent) else 1
            ways[d]+=1
            if d==1:
                assert any(not Z&~L for L in N1)
                if any(Z&~L==0 for L in N1[:2]) and all(Z&~L!=0 for L in N1[2:]):
                    delicate+=1
            elif d==2:
                assert not Z&~nullmask(48)
    print('graphs',1<<len(more),'rank_counts',ways,'rank1_need_pair',delicate,'minors',twodet)
if __name__=='__main__':check()

