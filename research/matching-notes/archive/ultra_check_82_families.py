"""Round 82. Explicit simple bipartite c=0 examples; pure Python 3.11.
The very long bundles of H are specified by (length, red count). Only
A and small independently shortened test bundles are expanded by default.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb, isqrt


class Graph:
    def __init__(self):
        self.n=0
        self.e=[]
    def point(self):
        self.n+=1
        return self.n-1
    def path(self,a,b,length,red=0):
        assert length>=2 and 0<=red<=(length+1)//2
        r=[]
        for j in range(length):
            v=b if j==length-1 else self.point()
            r.append(len(self.e))
            self.e.append((a,v,int(j%2==0 and j//2<red)))
            a=v
        return r
    def check(self):
        e={tuple(sorted((a,b))) for a,b,_ in self.e}
        assert len(e)==len(self.e) and all(a!=b for a,b in e)
        neigh=[set() for _ in range(self.n)]
        for a,b,c in self.e:
            neigh[a].add(b)
            neigh[b].add(a)
        colours={}
        for root in range(self.n):
            if root in colours:continue
            colours[root]=0
            todo=[root]
            while todo:
                i=todo.pop()
                for j in neigh[i]:
                    if j not in colours:
                        colours[j]=1-colours[i]
                        todo.append(j)
                    assert colours[j]!=colours[i]
        return max(map(len,neigh))
    def exact(self,target):
        # Direct PM enumeration by minimum available degree and forced edges.
        adj=[[] for _ in range(self.n)]
        for i,(a,b,c) in enumerate(self.e):
            adj[a].append((i,b,c))
            adj[b].append((i,a,c))
        def search(left,needed,taken):
            while left:
                if not (0<=needed<=len(left)//2):return
                v=min(left,key=lambda u:sum(w in left for _,w,_ in adj[u]))
                choices=[(i,w,c) for i,w,c in adj[v] if w in left]
                if len(choices)!=1:
                    for i,w,c in choices:
                        yield from search(left-{v,w},needed-c,taken|{i})
                    return
                (i,w,c),=choices
                needed-=c
                taken.add(i)
                left.remove(v)
                left.remove(w)
            if not needed:yield frozenset(taken)
        return list(search(set(range(self.n)),target,set()))


def family_A(m,connected=True):
    G=Graph()
    prev=None
    for g in range(m+1):
        a,b=G.point(),G.point()
        if connected and prev is not None:
            G.e.append((prev,a,0))
        prev=b
        if g==m:
            G.path(a,b,2*m+1,0)
            G.path(a,b,2*m+1,m)
        else:
            for _ in range(2):
                v,w=G.point(),G.point()
                G.path(a,v,12*m)
                G.path(v,w,3)
                G.path(v,w,3,1)
                G.path(w,b,2)
    return G


def test_A():
    for m in range(1,5):
        G=family_A(m)
        assert G.check()==3
        assert G.n+len(G.e)==48*m*m+39*m+4
        reds=[x for a,b,c in G.e if c for x in (a,b)]
        assert len(reds)==len(set(reds))==6*m
        F=G.exact(m)
        assert len(F)==2**(m+1)
        delta=min(len(x^y) for x,y in combinations(F,2))
        dif={(x-y,y-x) for x in F for y in F if x!=y and len(x^y)<2*delta}
        B=max(sum(x!=y and len(x^y)<2*delta for y in F) for x in F)
        assert delta==10*m+2 and len(dif)==len(F) and B==1
        print("A m,V,E,PM,d,directions,near fixed",m,G.n,len(G.e),len(F),delta,len(dif),B)


def Hdata(p,h):
    # Ordered copy indices i=(variable,position). All three tags indexed from 0.
    assert p>h>=1 and all(p%q for q in range(2,isqrt(p)+1))
    L=2*(h+1)*p
    K=(p+h)*L
    tags=[]
    for i in range(p+h):
        main=[h+1]*L
        if i<p:
            uses=[0]+[j for j in range(1,h+1) for _ in range(pow(i,j,p))]
            assert len(uses)<=L//2
            for k,row in enumerate(uses): main[2*k]=row
        else:
            for k in range(p): main[2*k+1]=1+i-p
        for k in range(L):
            tags.append((i*(L//2)+k//2, i*(L//2)+((k-1)%L)//2, main[k]))
    dims=(K//2,K//2,h+2)
    base=K+1
    W=base**3
    cheap=2*W+1
    primary=(10*h+1)*cheap
    heavy=4*(h+1)*L*primary+1
    bundles=[[(heavy,i*base**g) for i in range(count)] for g,count in enumerate(dims)]
    code=lambda t:t[0]+t[1]*base+t[2]*base**2
    bundles.append([(primary if i<p*L else cheap,W-code(t)) for i,t in enumerate(tags)])
    return L,tags,W,bundles


def expand_bundles(bundles,split=False):
    # Literal graph generator. Highly expensive for Hdata; use only tiny bundles.
    G=Graph()
    previous=None
    for bundle in bundles:
        def terminals():
            if not split:return [G.point()]*len(bundle)
            points=[G.point() for _ in range(2*len(bundle)-1)]
            for a,b in zip(points,points[1:]):
                G.e.append((a,b,0))
            return points[::2]
        left,right=terminals(),terminals()
        if split and previous is not None:
            G.e.append((previous,left[0],0))
        previous=right[0]
        for (length,red),s,t in zip(bundle,left,right):
            assert length%2 and length>=3
            G.path(s,t,length,red)
    return G


def check_H(p,h,k):
    L,tags,W,bundles=Hdata(p,h)
    K=len(tags)
    # Decode the one admissible triple for each private index from its deficit.
    for i,(length,red) in enumerate(bundles[-1]):
        v=W-red
        back=[]
        for g in range(3):
            v,digit=divmod(v,K+1)
            back.append(digit)
            assert digit<len(bundles[g])
        assert tuple(back)==tags[i] and v==0
    for bundle in bundles:
        for length,red in bundle:
            assert length%2 and length>=3 and 0<=2*red<=length+1
    dims=[len(group) for group in bundles]
    E=sum(length for group in bundles for length,_ in group)
    V=8+E-sum(dims)
    short=2*(h+1)*L*bundles[-1][0][0]
    classes=defaultdict(list)
    for S in combinations(range(p),k):
        classes[tuple(sum(pow(i,j,p) for i in S)%p for j in range(1,h+1))].append(S)
    pool=max(classes.values(),key=len)
    assert len(pool)*p**h>=comb(p,k)
    base=set(pool[0])
    vals=[]
    for U in pool[1:]:
        x=[int(i in U)-int(i in base) for i in range(p)]
        y=[]
        for j in range(1,h+1):
            q,r=divmod(sum(a*pow(i,j,p) for i,a in enumerate(x)),p)
            assert not r
            y.append(q)
        coeff=[v*(-1)**k for v in x+y for k in range(L)]
        assert sum(coeff)==0
        for g in range(3):
            rows=Counter()
            for t,a in zip(tags,coeff): rows[t[g]]+=a
            assert all(a==0 for a in rows.values())
        length=sum(abs(a)*b[0] for a,b in zip(coeff,bundles[-1]))
        assert short<=length<2*short
        vals.append(length)
    print("H p,h,k,K,V+E,group,lower,min/max witness",p,h,k,K,V+E,len(pool),short,
          (min(vals),max(vals)) if vals else None)
    return bundles


def check_lifting():
    # Fully expand an independent tiny instance with heterogeneous odd lengths.
    tags=[(0,1,0),(1,0,1),(1,1,0)]
    bundles=[[(3,0),(3,1)],[(3,0),(5,2)],[(3,0),(9,4)]]
    bundles.append([(17+2*i,8-a-2*b-4*c) for i,(a,b,c) in enumerate(tags)])
    G=expand_bundles(bundles)
    G.check()
    F=G.exact(8)
    assert len(F)==len(tags)
    expected=[]
    for i,j in combinations(range(len(tags)),2):
        x,y=tags[i]+(i,),tags[j]+(j,)
        expected.append(sum(D[a][0]+D[b][0] for D,a,b in zip(bundles,x,y) if a!=b))
    assert sorted(expected)==sorted(len(A^B) for A,B in combinations(F,2))
    print("odd paths",G.n,len(G.e),len(F),sorted(expected))
    graph=expand_bundles(bundles,split=True)
    assert graph.check()<=3
    family=graph.exact(8)
    assert len(family)==len(tags)
    predicted=[]
    for i,j in combinations(range(len(tags)),2):
        x,y=tags[i]+(i,),tags[j]+(j,)
        predicted.append(sum(D[a][0]+D[b][0]+4*abs(a-b)
                             for D,a,b in zip(bundles,x,y) if a!=b))
    assert sorted(predicted)==sorted(len(A^B) for A,B in combinations(family,2))
    print("subcubic lift",graph.n,len(graph.e),len(family),sorted(predicted))


if __name__=="__main__":
    test_A()
    check_lifting()
    for case in [(7,1,2),(13,2,3),(29,3,5)]:
        check_H(*case)

