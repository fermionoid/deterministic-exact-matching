"""Pure integer check. No LP solver, numerical tolerances or third-party imports."""
from collections import Counter, defaultdict
from pathlib import Path

def physical(K,A,B):
    assert K%4==0
    assert all(sorted(v for b in side for v in b)==list(range(K)) for side in (A,B))
    return ([(2*i,2*i+1,0) for i in range(K)]
        +[(2*i+1,(2*i+2)%(2*K),1) for i in range(K)]
        +[(2*a+d,2*b+d,1) for d,side in enumerate((A,B)) for a,b in side])

def spectrum(K,E):
    # Branch at a fixed unmatched vertex. Sum over every physical matching once.
    cover=Counter()
    def rec(U,w):
        if not U:
            cover[w]+=1
            return
        v=min(U)
        for a,b,c in E:
            if v in (a,b) and a in U and b in U:
                rec(U-{a,b},w+c)
    rec(set(range(2*K)),0)
    assert cover[K//2]==0
    return sorted(cover.items())

def checkroot(K,E,o,den,x,outside):
    u0=o^1
    P=[(o+j*(u0-o))%(2*K) for j in range(1,2*K)]
    R={(v,s) for v in P[1:-1] for s in range(K+1)}|{(P[0],K),(P[-1],0),(o,K//2)}
    C={(v,t) for v in P for t in range(K)}
    assert len(R)==len(C)==(2*K-1)*K
    path={k for k,(a,b,c) in enumerate(E[:2*K]) if o not in (a,b)}
    assert {frozenset(E[k][:2]) for k in path}=={frozenset(p) for p in zip(P,P[1:])}
    cap={(0,v,s):den for v,s in R}
    cap.update({(1,v,t):den for v,t in C})
    count=[0]*len(E)
    def take(a,b,k,amount):
        assert type(amount)==int and 0<=amount<=den
        v,w,c=E[k]
        assert a[0]==0 and b[0]==1 and {a[1],b[1]}=={v,w}
        assert a[2]-b[2]==c
        cap[a]-=amount;cap[b]-=amount
        assert min(cap[a],cap[b])>=0
        count[k]+=amount
    for k,code,amount in outside:
        assert k not in path and code
        a,b,c=E[k]
        if code<0:a,b=b,a
        # code is signed (column time + 1) in the generic format.
        t=abs(code)-1
        take((0,a,t+c),(1,b,t),k,amount)
    adj={v:{} for v in cap}
    for k in path:
        a,b,c=E[k]
        for v,w in [(a,b),(b,a)]:
            for t in range(K):
                i=(0,v,t+c);j=(1,w,t)
                if i in cap and j in cap:
                    adj[i][j]=k;adj[j][i]=k
    stack=[i for i,D in adj.items() if len(D)==1]
    while stack:
        i=stack.pop()
        if not adj[i]:continue
        j,k=adj[i].popitem()
        del adj[j][i]
        a,b=(i,j) if i[0]==0 else (j,i)
        take(a,b,k,cap[i])
        if len(adj[j])==1:stack.append(j)
    assert not any(adj.values())
    assert not any(cap.values())
    assert count==[den*K*(k in path)+x[k] for k in range(3*K)]

def verify_half():
    K=12
    A=[(0,10),(1,9),(2,5),(3,11),(4,6),(7,8)]
    B=[(0,4),(1,3),(2,11),(5,6),(7,10),(8,9)]
    E=physical(K,A,B)
    print('spectrum',spectrum(K,E))
    blue=range(K); chords=range(2*K,3*K)
    for M in [blue,chords]:
        assert sorted(v for k in M for v in E[k][:2])==list(range(2*K))
    x=[int(k in blue)+int(k in chords) for k in range(3*K)]
    assert sum(x[k]*E[k][2] for k in range(len(E)))==K
    lines=Path(__file__).with_name('ultra_check_179_half.txt').read_text().splitlines()
    assert len(lines)==2*K
    for o,row in enumerate(lines):
        codes=list(map(int,row.split()))
        assert len(codes)==K
        outside=[(2*K+i,z,1) for i,z in enumerate(codes)]
        outside.append((o//2,(1 if o%2==0 else -1)*(1+K//2),1))
        checkroot(K,E,o,2,x,outside)
    print('all 24 roots verified exactly, denominator 2')

if __name__=='__main__':
    verify_half()


def local_counts(K,A,B):
    E=physical(K,A,B)
    cnt=Counter()
    def rec(U,opened,wt):
        if not U:
            cnt[opened,wt]+=1
            return
        v=min(U)
        for k,(a,b,c) in enumerate(E):
            if v in (a,b) and a in U and b in U:
                rec(U-{a,b},opened or k==2*K-1,wt+c)
    rec(set(range(2*K)),False,0)
    return cnt

def six_blocks():
    small=([(0,1),(2,3)],[(0,3),(1,2)])
    large=([(0,1),(2,5),(3,6),(4,7)],[(0,3),(1,2),(4,5),(6,7)])
    parts=[small,large]*3
    A=[];B=[];block=[];K=0
    for i,(a,b) in enumerate(parts):
        A.extend((K+x,K+y) for x,y in a)
        B.extend((K+x,K+y) for x,y in b)
        K+=2*len(a)
        block.extend([i]*(2*len(a)))
    E=physical(K,A,B)
    assert K==36
    p=local_counts(4,*small);q=local_counts(8,*large)
    print('small',sorted(p.items()),'large',sorted(q.items()))
    for state in (False,True):
        weights={0}
        for mult in [p,q]*3:
            weights={a+b for a in weights for op,b in mult if op==state}
        assert 18 not in weights
        print('open' if state else 'closed',sorted(weights))
    return K,E,block

def verify_strong():
    K,E,block=six_blocks()
    def x_of(on):
        # 0=blue everywhere in block, 2=chords everywhere, 1=half and half.
        z=[]
        for i,(a,b,c) in enumerate(E):
            t=on[block[a//2]]
            if i>=2*K:assert block[a//2]==block[b//2]
            z.append(2-t if i<K else 0 if i<2*K else t)
        p=[k for k,u in enumerate(z) if u==2 or (u==1 and k<K)]
        q=[k for k,u in enumerate(z) if u==2 or (u==1 and k>=2*K)]
        for M in [p,q]:
            assert sorted(v for k in M for v in E[k][:2])==list(range(2*K))
        assert all((k in p)+(k in q)==u for k,u in enumerate(z))
        assert sum(z[K:])==K
        return z
    instances=[[0,1,2,1,1,1],[1,0,1,2,1,1]]
    X=[x_of(on) for on in instances]
    labels={frozenset((a,b)):k for k,(a,b,c) in enumerate(E)}
    assert len(labels)==len(E)
    def shift(v,j):return (v+24*j)%(2*K)
    def edge(k,j):
        a,b,c=E[k]
        u=shift(a,j);v=shift(b,j)
        k2=labels[frozenset((u,v))]
        assert c==E[k2][2]
        return k2,1 if E[k2][0]==u else -1
    modes={}
    for m in range(2):
        for j in range(3):
            y=[-1]*len(E)
            for k in range(len(E)):
                k2,_=edge(k,j);y[k2]=X[m][k]
            assert y==x_of(instances[m][-2*j:]+instances[m][:-2*j])
            modes[m,j]=y
    mean=x_of([1]*6)
    for k in range(len(E)):
        assert sum(y[k] for y in modes.values())==6*mean[k]
        assert max(y[k] for y in modes.values())==2*mean[k]
    visited=set()
    records=Path(__file__).with_name('ultra_check_179_pins.txt').read_text().splitlines()
    assert len(records)==2*2*K
    denominators=[]
    for row in records:
        mode,o,d,*data=map(int,row.split())
        assert mode in (0,1) and 0<=o<2*K and d>0 and d%2==0 and len(data)%3==0
        denominators.append(d)
        for j in range(3):
            root=shift(o,j)
            key=(mode,j,root)
            assert key not in visited
            visited.add(key)
            outside=[]
            for i in range(0,len(data),3):
                k,s,w=data[i:i+3]
                assert 0<=k<len(E) and 0<abs(s)<=K and 0<w<=d
                eq,sgn=edge(k,j)
                outside.append((eq,sgn*s,w))
            x=[u*(d//2) for u in modes[mode,j]]
            checkroot(K,E,root,d,x,outside)
    assert len(visited)==432
    print('all',len(visited),'lifts verified, max denominator',max(denominators),
          'positive edges with a unit witness',sum(mean))

if __name__=='__main__':
    verify_strong()
