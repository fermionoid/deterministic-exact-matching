"""Small finite adversarial checks of signed_trails.md. Independent of any project code.
Distances, ranks of cycle spaces and ground truth are obtained by subset enumeration.
"""
from collections import Counter,defaultdict
from itertools import combinations,product
from random import Random


def ids(x):
    while x:
        bit=x&-x
        yield bit.bit_length()-1
        x-=bit


def insert(rows,word):
    while word:
        pivot=word.bit_length()
        if pivot not in rows:
            rows[pivot]=word
            return True
        word^=rows[pivot]
    return False


def weight_count(x):
    return bin(x).count('1')


def features(m,d):
    mon=[a for a in range(1<<m) if weight_count(a)<=d]
    return [sum(1<<i for i,a in enumerate(mon) if x&a==a) for x in range(1<<m)]


class Graph:
    def __init__(self,n,E):
        self.n,self.E,self.m=n,E,len(E)
        self.F=sum(1<<i for i,(a,b,w) in enumerate(E) if w<0)
        self.bd=[]
        self.cost=[]
        self.val=[]
        self.classes=defaultdict(list)
        for x in range(1<<self.m):
            degree=[0]*n
            fee=0
            for e in ids(x):
                u,v,c=E[e]
                degree[u]+=1
                degree[v]+=1
                fee+=c
            key=sum((a%2)<<i for i,a in enumerate(degree))
            self.classes[key].append(x)
            self.bd.append(key)
            self.cost.append(fee)
            self.val.append((fee<<self.m)+x)
        self.even=sorted(self.classes[0],key=self.val.__getitem__)

    def conservative(self):
        return self.even[0]==0

    def prepare(self):
        assert self.conservative()
        self.D={(v,v):0 for v in range(self.n)}
        self.trees=[]
        self.marks=[]
        for e,(u,v,w) in enumerate(self.E):
            if w>=0:
                self.marks.append((u,v,1<<e))
                if u!=v:
                    self.marks.append((v,u,1<<e))
        for u,v in combinations(range(self.n),2):
            domain=self.classes.get((1<<u)|(1<<v),[])
            positive=[x for x in domain if not(x&self.F)]
            if positive:
                z=min(positive,key=self.val.__getitem__)
                self.D[u,v]=self.D[v,u]=z
            negative=[x for x in domain if not(x&~self.F)]
            assert len(negative)<=1
            if negative:
                self.trees.append((u,v,negative[0]))
        # Two paths are in the same negative component iff their starting
        # vertices are connected by a negative path.
        self.which={}
        self.groups=defaultdict(list)
        for u,v,p in self.trees:
            key=min([u]+[a for a,b,_ in self.trees if b==u])
            self.which[p]=key
            self.groups[key].append((u,v,p))

    def lists(self,d):
        # Enumerate every unordered list, including singleton choices.
        def step(j,L,used):
            yield L
            if len(L)==2*d:
                return
            for h in range(j,len(self.trees)):
                path=self.trees[h]
                if not (path[2]&used):
                    yield from step(h+1,L+(path,),used|path[2])
        yield from step(0,(),0)

    def parts(self,L):
        seen={self.which[p] for _,_,p in L}
        return [[t] for t in L]+[lst for key,lst in self.groups.items() if key not in seen]

    def mandatory(self,phi):
        rows={}
        return [x for x in self.even if insert(rows,phi[x])]

    def dp(self,d,options=(),stats=None):
        if stats is None:
            stats=Counter()
        self.prepare()
        phi=features(self.m,d)
        final=set()
        for L in self.lists(d):
            if 'single' in options and L:
                continue
            if 'vertex' in options:
                vertices=[{v for e in ids(p) for v in self.E[e][:2]} for _,_,p in L]
                if any(a&b for a,b in combinations(vertices,2)):
                    continue
            stats['lists']+=1
            parts=self.parts(L)
            transitions=[]
            for bit,paths in enumerate(parts):
                for a,b,p in paths:
                    transitions.extend([(1<<bit,a,b,p),(1<<bit,b,a,p)])
            transitions.extend((0,a,b,p) for a,b,p in self.marks)
            # Each slot is (layer, phase), open before closed. Within each
            # state naturally discard duplicate masks of greater walk cost.
            slots=[defaultdict(dict) for _ in range(2*(1+d+len(parts)))]
            def send(slot,state,x,c):
                row=slots[slot][state]
                if x not in row or c<row[x]:
                    row[x]=c
            send(1,(0,0,-1,-1),0,0)
            for pos,layer in enumerate(slots):
                isclosed=pos%2
                for (mask,i,s,v),pool in layer.items():
                    assert isclosed==(s<0) and pos//2==weight_count(mask)+i
                    stats['states']+=1
                    basis={}
                    for x,c in sorted(pool.items(),key=lambda t:(t[1],t[0]),reverse='reverse' in options):
                        assert self.bd[x]==(0 if isclosed else (1<<s)^(1<<v))
                        assert self.val[x]<=c
                        stats['cost slack']+=self.val[x]<c
                        stats['negative prefix']+=c<0
                        if 'raw' not in options and not insert(basis,phi[x]):
                            stats['discarded']+=1
                            continue
                        stats['kept']+=1
                        if isclosed:
                            if 'last' not in options or pos==len(slots)-1:
                                final.add(x)
                        elif (v,s) in self.D:
                            path=self.D[v,s]
                            send(pos+1,(mask,i,-1,-1),x^path,c+self.val[path])
                        for bit,a,b,p in transitions:
                            if bit&mask or (bit==0 and i==d):
                                continue
                            for root in (range(self.n) if isclosed else (s,)):
                                pair=(root if isclosed else v,a)
                                if pair not in self.D:
                                    continue
                                conn=self.D[pair]
                                if bit:
                                    assert not (x&p)
                                send((pos//2+1)*2,(mask|bit,i+(bit==0),root,b),
                                     x^conn^p,c+self.val[conn]+self.val[p])
                layer.clear()
        return final


def check(g,d,stats):
    phi=features(g.m,d)
    need=set(g.mandatory(phi))
    outcome=g.dp(d,stats=stats)
    assert need<=outcome<=set(g.even),(g.n,g.E,d,need-outcome)
    stats['tests']+=1
    stats['mandatory']+=len(need)
    stats['candidate sets']+=len(outcome)
    for x in need:
        sub=[z for z in g.even if not z&~(x|g.F)]
        assert len(sub)<=1<<d
        assert all(g.val[x^z]<g.val[x] for z in sub if z)


def fixed():
    disconnected=Graph(4,[(0,1,-1),(1,2,-1),(2,3,-1),(0,1,1),(2,3,1)])
    shared=Graph(5,[(0,i,-1) for i in range(1,5)]+[(1,2,2),(3,4,2)])
    for g,goal in [(disconnected,29),(shared,63)]:
        assert goal in g.dp(2) and goal not in g.dp(2,['single'])
        alt=g.dp(2,['vertex'])
        assert (goal in alt)==(goal==29)
        print('two-path example',goal,'true masks',g.even,'single misses, vertex-disjoint succeeds?',goal in alt)
    one=Graph(1,[(0,0,1)])
    assert 0 in one.dp(1) and 0 not in one.dp(1,['last'])
    print('only highest layer',one.dp(1,['last']))
    return [disconnected,shared,one,
            Graph(0,[]),
            Graph(1,[(0,0,0),(0,0,0),(0,0,3)]),
            Graph(3,[(0,1,-7),(1,2,-2),(0,2,9),(0,1,11),(1,1,0)]),
            Graph(4,[(0,1,-(1<<512)),(2,3,-8),(0,2,(1<<512)+8),(1,3,0),(0,3,(1<<513)),(2,2,0)])]


def stress():
    g=Graph(3,[(0,1,1)]*3+[(0,2,1),(1,2,1)])
    vals=[]
    for opt in [(),('reverse',)]:
        ans=g.dp(1,opt)
        vals.append(min((g.cost[x],x) for x in ans if x&2))
        print('pivot order',opt,sorted(ans),vals[-1])
    assert [a for a,b in vals]==[2,3]
    dense=Graph(4,[(0,1,-1),(2,3,-1),(0,2,1),(1,3,1),(0,3,1),(1,2,1),
                   (0,0,0),(1,1,0),(0,1,1),(2,3,1)])
    stats=Counter()
    for d in (1,2,3):
        check(dense,d,stats)
    for k in (2,3,4):
        g=Graph(2*k,[(2*i,2*i+1,-1) for i in range(k)]+[(2*i,2*i+1,1) for i in range(k)]
                  +[(2*i+1,(2*i+2)%(2*k),1) for i in range(k)])
        check(g,1 if k==4 else 2,stats)
        assert len(g.groups)==k
    # A zero-cost cycle all of whose k negative components can be used with d=1.
    g=Graph(12,[(i,(i+1)%12,1 if i%2 else -1) for i in range(12)])
    check(g,1,stats)
    assert len(g.groups)==6 and g.even==[0,4095]
    print('additional DP checks',sorted(stats.items()))


def main():
    rng=Random(81206)
    samples=fixed()
    stats=Counter()
    for n in range(1,4):
        choices=[(a,b,c) for a in range(n) for b in range(a,n) for c in (-1,0,1)]
        for j in range(3):
            for E in product(choices,repeat=j):
                g=Graph(n,E)
                if g.conservative():
                    samples.append(g)
    for rep in range(55):
        n=rng.randrange(2,6)
        m=rng.randrange(3,8)
        costs=[rng.choice([-7,-3,-1,0,0,1,2,3,7,12]) for i in range(m)]
        E=[(rng.randrange(n),rng.randrange(n),c) for c in costs]
        raw=Graph(n,E)
        chosen=rng.choice(list(raw.classes.values()))
        j=min(chosen,key=raw.val.__getitem__)
        samples.append(Graph(n,[(a,b,-w if (j>>i)&1 else w) for i,(a,b,w) in enumerate(E)]))
    for h,g in enumerate(samples):
        for d in range(min(2,g.m)+1):
            check(g,d,stats)
        stats['signed']+=g.F!=0
        stats['k>=2']+=len(g.groups)>=2
        if h%100==0: print('samples done',h+1,flush=True)
    print('finite DP checks',len(samples),sorted(stats.items()))


if __name__=='__main__':
    main()
    stress()
