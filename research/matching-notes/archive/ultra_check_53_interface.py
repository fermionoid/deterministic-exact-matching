"""Check every symbolic interface row and all finite label implications in sections 2 and 3."""
from itertools import combinations,product
from collections import defaultdict
def symbolic():
    # Integers are free cost coefficients on a,b*,lambda,mu; reduction mod two gives tags.
    A,B,L,M=[tuple(int(i==j) for i in range(4)) for j in range(4)]
    O=(0,)*4
    def plus(x,y):return tuple(a+b for a,b in zip(x,y))
    def minus(x,y):return tuple(a-b for a,b in zip(x,y))
    K=plus(L,M)
    N=minus(plus(A,M),B)
    def check(internal,edges,expected):
        got=defaultdict(list)
        for p in range(1<<len(edges)):
            cost=O;V=''
            for i,(e,v) in enumerate(edges):
                if p>>i&1:V+=e;cost=plus(cost,v)
            if len(set(V))!=len(V) or not set(internal)<=set(V):continue
            got[''.join(i for i in 'ABxt' if i in V)].append(cost)
        assert {x:sorted(v) for x,v in got.items()}=={x:sorted(v) for x,v in expected.items()},got
        return sum(map(len,got.values()))
    base={'':[O],'AB':[O],'Bx':[A],'Ax':[B],'ABxt':[K]}
    triangle=[('AB',O),('Bx',A),('Ax',B)]
    counts=[check('',triangle+[('At',minus(K,A))],dict(base,At=[minus(K,A)])),
            check('',triangle+[('Bx',L),('At',M)],dict(base,At=[M],Bx=[A,L],ABxt=[K,plus(A,M)])),
            check('',triangle+[('Bt',minus(K,B))],dict(base,Bt=[minus(K,B)]))]
    edges=[('AB',O),('zw',O),('Bx',L),('Bz',O),('Az',minus(B,A)),('wx',A),('wt',N)]
    counts.append(check('zw',edges,dict(base,Bx=[A,L],At=[M],Bt=[N])))
    for p,T,want in [([3,5],'Bx',A),([2,4,6],'ABxt',K),([4,5],'Ax',B)]:
        V='';c=O;n=0
        for i in p:
            e,v=edges[i];V+=e;c=plus(c,v)
            n+=sum(a in 'ABz' for a in e)==1
        assert len(set(V))==len(V) and set(V)==set(T+'zw') and c==want
        assert n==int(T=='ABxt')
    print('symbolic rows',counts)
def lower():
    # Every lower bound encoded by a pair (integer, strict).
    def test(j):
        r=1-j
        bounds={}
        def assign(keys,f,strict=False):
            for k in keys:
                bounds[k]=[(f(i),int(strict)) for i in range(2)]
        assign(['','CD','EH','CDEH'],lambda i:3*i)
        assign(['DE'],lambda i:3*i-2)
        assign(['CH'],lambda i:2-3*i)
        assign(['CDEy','Ey'],lambda i:3*i-2,True)
        assign(['DEHy','Dy'],lambda i:3*(i^j)-2,True)
        assign(['Cy'],lambda i:-3*i,True)
        assign(['Hy'],lambda i:-3*(i^j),True)
        assign(['CEHy'],lambda i:-3*i)
        assign(['CDHy'],lambda i:-3*(i^j))
        def cases(X,Y,p):
            u,v=set(X),set(Y);d=u^v
            assert len(d)==4
            for a in d-{min(d)}:
                Z={min(d),a}
                mk=lambda W:''.join(x for x in 'CDEHy' if x in W)
                for i in range(2):yield mk(u^Z),i,mk(v^Z),i^p
        def good(A,i,B,l,strict):
            x,u=bounds[A][i];y,v=bounds[B][l]
            return x+y>0 or x+y==0 and (u+v>0 or not strict)
        for X,Y,p in [('CE','CDHy',0),('DH','CEHy',j),('CE','DH',0)]:
            assert all(good(*T,False) for T in cases(X,Y,p))
        for key in ['CE','DH']:
            bounds[key]=[None,None];bounds[key][j]=(0,0)
        for X,p,expected in [('CEHy',0,{'CE':r,'Hy':r}),('CDHy',j,{'DH':r,'Cy':1})]:
            left=[]
            for A,i,B,l in cases('',X,p):
                if not bounds[A][i] or not bounds[B][l] or not good(A,i,B,l,True):
                    left.append({A:i,B:l})
            assert left==[expected],left
    for j in range(2):test(j)
    print('exchange bounds verified for j=0,1')
if __name__=='__main__':
    symbolic()
    lower()

