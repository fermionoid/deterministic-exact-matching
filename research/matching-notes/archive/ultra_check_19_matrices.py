"""Construct true moments directly from perfect matchings, test affine and integer boundaries."""
from functools import lru_cache
from itertools import combinations
from fractions import Fraction as F
from ultra_check_19_psd import read,edges,from_file,identity,squares,rank_mod


def true_moments(m,E):
    n=len(E)
    adj=[[] for _ in range(m)]
    for e,(u,v,c) in enumerate(E):
        adj[u].append((e,1<<(v-m),c))
    @lru_cache(None)
    def possible(rest):
        if not rest:
            return ()
        i=m-bin(rest).count('1')
        return tuple((e,y,c) for e,y,c in adj[i] if rest&y and (rest==y or possible(rest^y)))
    cnt=[0]*(m+1)
    out=[[[0]*n for _ in E] for _ in cnt]
    path=[]
    def visit(rest,t):
        if rest:
            for e,y,c in possible(rest):
                path.append(e)
                visit(rest^y,t+c)
                path.pop()
            return
        A=out[t]
        cnt[t]+=1
        for i in path:
            A[i][i]+=1
        for i,j in combinations(path,2):
            A[i][j]+=1
    visit((1<<m)-1,0)
    possible.cache_clear()
    for A in out:
        for i,j in combinations(range(n),2):
            A[i][j]=A[j][i]=A[i][j]+A[j][i]
    return cnt,out


def integer_bound(E,G,z,J,h):
    # Sum (X-h)(X-h-1) for X counting edges in J. True matchings give >=0.
    first=sum(G[i][i] for i in J)
    second=sum(G[i][j] for i in J for j in J)
    return first,second,second-(2*h+1)*first+h*(h+1)*z


def run(m,s,file):
    E=edges(m,s)
    D,V=read(m,file)
    Z,M=from_file(m,E,V)
    truth,A=true_moments(m,E)
    assert truth==([4,0,256,0,2176,0,5888,0,7280,0,4864,0,1792,0,256,0,16] if m==16
      else [4,0,400,0,4700,0,21760,0,49940,0,62736,0,45420,0,19200,0,4420,0,400,0,16])
    print('true',m,truth,sum(truth),flush=True)
    ranks=[]
    cut=[i for i,(u,v,c) in enumerate(E) if v-m<u]
    assert len(cut)==s+3
    neg=[]
    tiny=[i for i,(u,v,c) in enumerate(E) if u<4 and (v-m-u)%m==s]
    for t,count in enumerate(truth):
        assert not count or t%2==0
        identity(E,m,t,count,A[t])
        if m==20:
            assert not count or not Z[t]
            assert count or not any(any(row) for row in A[t])
            if count:
                assert not any(any(row) for row in M[t])
            G=[[a*D+b for a,b in zip(row,row2)] for row,row2 in zip(A[t],M[t])]
            r=count*D+Z[t]
            if count:
                # Positive multiple of a true Gram matrix; check rank separately.
                assert G==[[a*D for a in row] for row in A[t]]
                rank=squares(A[t])[0]
            else:
                rank=rank_mod(G)  # exact special-layer rank tested by ultra_check_19_psd
        else:
            G=M[t]
            r=Z[t]
            rank=rank_mod(G)
        affine,cov=identity(E,m,t,r,G)
        assert affine==rank and cov==max(0,rank-1)
        ranks.append(rank)
        X,Y,L=integer_bound(E,G,r,cut,2)
        assert integer_bound(E,A[t],count,cut,2)[-1]>=0
        if L<0:
            neg.append(t)
            print('wrap edges',m,t,'scaled mass first second lower',r,X,Y,L,
                  'true lower',integer_bound(E,A[t],count,cut,2)[-1],flush=True)
        if m==16 and t==12:
            X,Y,L=integer_bound(E,G,r,tiny,1)
            assert len(tiny)==4 and L==-19059516649499995320122880
            print('four edges',X,Y,L,'true',integer_bound(E,A[t],count,tiny,1))
        J=[i for i,(u,v,c) in enumerate(E) if not u%2 and (v-m)%2]
        X,Y,L=integer_bound(E,G,r,J,t//2)
        assert 2*X==t*r and 4*Y==t*t*r
        if t%2 and r:
            assert 4*L==-r and m==20
            if t==9:
                print('t9 oriented crossing: mass, first, second, lower polynomial',
                      F(r,D),F(X,D),F(Y,D),F(L,D))
        else:
            assert L==0
    assert neg==([12] if m==16 else [7,9])
    print('full ranks',m,ranks,'true total',sum(truth),'test total',
          F(sum(Z),D)+(sum(truth) if m==20 else 0),flush=True)


if __name__=='__main__':
    run(16,5,'moment_missing.txt')
    run(20,9,'moment_extra.txt')
