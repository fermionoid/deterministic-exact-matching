"""Direct check of sections 2 and 3. No project modules."""
from collections import Counter,defaultdict
from itertools import permutations
from functools import lru_cache

def bits(x):
    while x:
        yield (x&-x).bit_length()-1
        x&=x-1


def ten():
    n,k=10,5
    E=[(0,7),(1,8),(2,0),(4,1),(5,2),(6,3),(7,5),(9,6)]
    cnt=Counter()
    cand=[{i,(i+1)%n}|{b for a,b in E if a==i} for i in range(n)]
    for p in permutations(range(n)):
        if all(x in cand[i] for i,x in enumerate(p)):
            cnt[sum(i!=x for i,x in enumerate(p))]+=1
    assert set(cnt)=={0,3,4,6,7,8,9,10}
    print('n=10 by size',sorted(cnt.items()))
    # State = two simultaneously occupied subsets plus shared unused extras.
    for sign in (1,-1):
        oriented=E if sign==1 else [(y,x)for x,y in E]
        tail={x:i for i,(x,y) in enumerate(oriented)}
        assert len(tail)==len(E)
        def step(S,z):
            T=0
            for a in bits(S):
                y=(a+sign)%n
                if a in tail and z>>tail[a]&1:y=oriented[tail[a]][1]
                if T>>y&1:return None
                T|=1<<y
            return T
        def options(S,left,inj):
            eligible=sum(1<<tail[u]for u in bits(S)if u in tail)&left
            z=eligible
            while True:
                T=step(S,z)
                if T is not None and T&inj==0:yield T|inj,z
                if not z:break
                z=(z-1)&eligible
        for v in range(n):
            @lru_cache(None)
            def solve(t,L,H,left):
                if t==n:
                    return () if left==0 and H==L==(1<<n)-1 else None
                inj=0 if t+1==k else 1<<v
                for ll,z in options(L,left,inj):
                    for hh,w in options(H,left^z,inj):
                        rest=solve(t+1,ll,hh,left^z^w)
                        if rest is not None:return ((z,w),)+rest
                return None
            pair=solve(0,1<<v,1<<v,255)
            assert pair is not None
            used=Counter()
            for masks in zip(*pair):
                occupied=set()
                for t in range(n+1):
                    if t!=k:
                        assert v not in occupied
                        occupied.add(v)
                    if t==n:break
                    order={x:(x+sign)%n for x in occupied}
                    for i in bits(masks[t]):
                        x,y=oriented[i]
                        assert x in occupied
                        order[x]=y;used[i]+=1
                    assert len(set(order.values()))==len(occupied)
                    occupied=set(order.values())
                assert occupied==set(range(n))
            assert used==Counter(range(8))
            print('F' if sign>0 else 'R',v,*(''.join('%02x'%z for z in line) for line in zip(*pair)))
            solve.cache_clear()


def make(R=30):
    pos=0;blocks=[];gaps=[]
    for i in range(6):
        blocks.append((pos,pos+1,pos+2))
        pos+=3
        size=R+2 if i==5 else 2*R+1
        gaps.append(list(range(pos,pos+size)))
        pos+=size
    n=pos
    def ports(i,clockwise):
        a,b,c=blocks[i]
        return (a,c) if clockwise==(i!=5) else (b,b)
    real={}
    for i in range(6):
        for d in (1,-1):
            j=3*(i//3)+(i+d)%3
            real[i,j]=(ports(i,d==1)[1],ports(j,d==1)[0])
    z=n-1
    pairs=sorted([(x,(y-1)%n) for x,y in real.values()],key=lambda e:(e[1]==z,e[0]))
    assert len(set(x for e in pairs for x in e))==24 and pairs[-1][1]==z
    parts=[]
    for i,gap in enumerate(gaps):
        unused=gap[:-1] if i<5 else gap[:-2]
        while unused:
            assert len(unused)>=R
            parts.append(unused[:R]);unused=unused[R:]
    assert len(parts)==11
    p=[z-1]
    for i,f in enumerate(pairs):
        p.extend(f)
        if i<11:p.extend(parts[i])
    assert sorted(p)==list(range(n)) and p[-1]==(p[0]+1)%n
    E={(x,(y+1)%n) for x,y in zip(p,p[1:])}
    assert len(E)==n-1 and all(x!=y and y!=(x+1)%n for x,y in E)
    assert set(real.values())<=E
    word=[q for i in p[::-1] for q in (i,(i+1)%n)]
    assert word[0]==word[-1]
    assert set(word[::2])==set(word[1::2])==set(range(n))
    assert {(word[i],word[i-1]) for i in range(2,2*n,2)}==E
    return n,blocks,real,E


def cycles(n,E):
    out=[[((i+1)%n)] for i in range(n)]
    for a,b in E:out[a].append(b)
    C=[]
    for a in range(n):
        def visit(xs):
            for y in out[xs[-1]]:
                if y==a:C.append(tuple(xs))
                elif len(xs)<12 and y>a and y not in xs:visit(xs+[y])
        visit([a])
    spectrum=Counter()
    masks=[sum(1<<x for x in S) for S in C]
    def collect(i,used):
        if i==len(C):
            spectrum[used.bit_count()]+=1
            return
        collect(i+1,used)
        if not used&masks[i]:collect(i+1,used|masks[i])
    collect(0,0)
    print('n',n,'short cycles',sorted(map(len,C)),'packings of short cycles',sorted(spectrum.items()))
    assert sorted(map(len,C))==[3]+[4]*6+[5,7,9] and 12 not in spectrum


def check(n,blocks,real,E):
    allbits=(1<<n)-1
    stats=Counter()
    def tour(core):
        # Form the actual directed closed walk before choosing a source.
        jumps=[real[i,j] for i,j in zip(core,core[1:]+core[:1])]
        W=[]
        for r,(x,y) in enumerate(jumps):
            u=jumps[r-1][1]
            assert 0<=x-u<=2 and u in blocks[core[r]] and x in blocks[core[r]]
            W.extend(range(u,x+1))
        return W
    def paths(v,d,g):
        key=lambda x:((x-v)*d)%n
        T=sorted(range(3*g,3*g+3),key=lambda i:min(map(key,blocks[i])))
        a,b,c=T
        def orient(S):
            W=tour(S)
            if d<0:W=W[::-1]
            label=list(map(key,W))
            m=min(label)
            assert label.count(m)==1
            r=label.index(m)
            L=label[r:]+label[:r]
            b=0
            while b+1<len(L) and L[b+1]==L[0]+b+1:b+=1
            assert b+1<len(L)
            gap=min(L[b+1:])-L[b]
            assert gap>=12
            stats['min tail gap']=min(stats.get('min tail gap',n),gap)
            assert L[0]+len(L)<=n
            return L,b
        long=orient([c,a,c,b])
        short=orient([a,b])
        assert len(long[0])==8 and len(short[0])==4
        assert len(set(long[0]))==7 and len(set(short[0]))==4
        return long,short
    def one(v,d,U,V):
        (L,_),(K,b)=sorted([U,V],key=lambda x:-x[0][0])
        h=len(L)
        m=L[0];a=K[0]
        stats['min bridge gap']=min(stats.get('min bridge gap',n),m-a-b)
        rows=[(i,i) for i in range(m)]
        rows.extend((x,m+r) for r,x in enumerate(L))
        rows.extend((i,i+h) for i in range(m-1,a+b,-1))
        rows.extend((K[r],a+h+r) for r in range(b,len(K)))
        rows.extend((i,i+12) for i in range(a-1,-1,-1))
        assert len(rows)==len(set(rows)) and rows[0]==(0,0)
        assert all(0<=t<n and 0<=i<n for i,t in rows)
        assert m-a-b>12
        stats['first min zero']+=int(a==0)
        stats['prefix '+str(b)]+=1
        stats['max time']=max(stats['max time'],max(t for i,t in rows))
        def P(i,t):
            return (i,t) if i>=t else (i+1,t+1)
        old=[P(i,t)for i,t in rows]
        assert len(set(old))==len(old) and (0,12) not in old and old[0]==(0,0)
        new=old[1:]+[(0,12)]
        overrides=defaultdict(list)
        activity=[(1<<t)-1 for t in range(n)]
        for (i,t),(j,h2) in zip(rows,new):
            if (i,t)==(j,h2):
                activity[t]&=~(1<<i)
            else:
                assert h2==t+1
                activity[t]|=1<<i
                if j!=(i+1)%n:overrides[t].append((i,j))
        # Independently simulate from injections, never consulting P for transitions.
        used=Counter()
        mask=0
        for t in range(n+1):
            if t!=12:
                assert not mask&1
                mask|=1
            if t==n:break
            assert mask==activity[t]
            extra=0
            for i,j in overrides[t]:
                assert mask>>i&1 and not(extra>>j&1)
                mask^=1<<i
                extra|=1<<j
                x=(v+i*d)%n;y=(v+j*d)%n
                edge=(x,y) if d>0 else (y,x)
                assert edge in E
                used[edge]+=1
            mask=((mask<<1)&allbits)|(mask>>(n-1))
            assert not mask&extra
            mask|=extra
        assert mask==allbits
        stats['integer flows']+=1
        return used
    for d in (1,-1):
        for v in range(n):
            X,x=paths(v,d,0);Y,y=paths(v,d,1)
            assert one(v,d,X,y)+one(v,d,x,Y)==Counter(real.values())
    print(dict(stats))


if __name__=='__main__':
    ten()
    n,blocks,real,E=make()
    print('blocks',blocks)
    print('physical real arcs', sorted(real.values()))
    assert n==355
    cycles(n,E)
    check(n,blocks,real,E)

