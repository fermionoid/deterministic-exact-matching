"""Weight-independent certificate. Uses only Python 3.11 standard library."""
from collections import defaultdict, Counter

D=(9,12,5,7,6,14,3,1,10,2,16,15,8,0,11,4,13)
n=len(D)
F=(tuple(range(n)),tuple((x+1)%n for x in range(n)),D)
G=tuple(tuple(f.index(y) for y in range(n)) for f in F)
codes={0:'B BB',1:'B D',2:'D',3:'D DD DB DDD',4:'B',5:'B BBDD',
       6:'DDB BB DDDD BDD',7:'D B DD',8:'B',9:'D',10:'D DB',11:'B BB BBB',
       13:'B BB',14:'B D DB',16:'D'}
target=(11,3,3)
def edge(i,c):return 1<<(3*i+c)
def sub(h,c):return tuple(x-int(j==c) for j,x in enumerate(h))
def counts(mask):return tuple(sum(bool(mask&edge(i,c)) for i in range(n)) for c in range(3))

def graph():
    for f in F:assert sorted(f)==list(range(n))
    for i in range(n):assert len({f[i] for f in F})==3
    for c,d in ((0,1),(0,2),(1,2)):
        x=0;seen=set()
        while x not in seen:
            seen.add(x);x=G[d][F[c][x]]
        assert x==0 and len(seen)==n

def enumerate_real():
    # In full states a=b=-1. Otherwise a,b are the missing left and right vertex.
    Z=defaultdict(list)
    def rec(a,i,free,mask,h):
        if i==n:
            assert free.bit_count()==int(a>=0)
            b=free.bit_length()-1
            Z[a,b,h].append(mask);return
        if i==a:rec(a,i+1,free,mask,h);return
        for c,f in enumerate(F):
            j=f[i]
            if free>>j&1:
                rec(a,i+1,free^(1<<j),mask|edge(i,c),tuple(t+(r==c) for r,t in enumerate(h)))
    for a in range(-1,n):rec(a,0,(1<<n)-1,0,(0,0,0))
    return Z

def virtual(Z):
    A=sum(edge(i,0) for i in range(n))
    Y={(-1,-1,target):A}
    for b in range(n):
        for word in ['']+codes.get(b,'').split():
            x=b;mask=A;seen={x}
            for s in word:
                c='ABD'.index(s)
                mask^=edge(x,0);mask|=edge(x,c)
                x=F[c][x]
                assert x not in seen
                seen.add(x)
            a=x
            mask^=edge(a,0)
            h=(10-len(word),3+word.count('B'),3+word.count('D'))
            assert (a,b,h) not in Y
            Y[a,b,h]=mask
    assert len(Y)==50
    byholes=defaultdict(set)
    for a,b,h in Z:byholes[a,b].add(h)
    for (a,b,h),mask in Y.items():
        assert (a,b,h) not in Z and min(h)>0
        g=counts(mask)
        assert mask in Z[a,b,g] and tuple(t-u for t,u in zip(h,g))==(-6,3,3)
        # Explicit test of a midpoint with the same two holes or the same full graph.
        assert any(tuple(2*t-u for t,u in zip(h,s)) in byholes[a,b] for s in byholes[a,b])
    return Y

def checkrows(Z,Y):
    stats=Counter();empty_pairs=Counter()
    for x in range(n+1):
        for y in range(n+1-x):
            h=(x,y,n-x-y)
            base=[sub(h,c) for c in range(3)]
            for a in range(n):
                for i in range(n):
                    left=[((a,F[c][i],base[c]),edge(i,c)) for c in range(3)]
                    right=[((G[c][i],a,base[c]),edge(G[c][i],c)) for c in range(3)]
                    for row in (left,right):
                        if i==a:row.append(((-1,-1,h),0))
                        regular=Counter();artificial=[];t=0
                        for key,e in row:
                            if key in Z:
                                t+=1
                                for mask in Z[key]:
                                    assert not (mask&e)
                                    regular[mask|e]+=1
                            elif key in Y:
                                assert not (Y[key]&e)
                                artificial.append(Y[key]|e)
                        stats[t,len(artificial)]+=1
                        # Real terms dominate artificial ones, regardless of edge weights.
                        if t:
                            assert t>=2 and set(regular.values())=={2}
                        elif artificial:
                            assert len(artificial)==2 and artificial[0]==artificial[1]
                            empty_pairs[i==a]+=1
    assert sum(stats.values())==2*n*n*(n+1)*(n+2)//2
    return stats,empty_pairs

if __name__=='__main__':
    graph()
    Z=enumerate_real();Y=virtual(Z)
    assert (-1,-1,target) not in Z
    print('real cells, full PMs, virtual cells',len(Z),sum(len(v) for (a,b,h),v in Z.items() if a<0),len(Y))
    st,ep=checkrows(Z,Y)
    print('rows',sum(st.values()),'by (#real, #virtual)',sorted(st.items()))
    print('purely virtual rows (diagonal, off)',ep[True],ep[False])

