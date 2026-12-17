"""Boundary examples. Certificates use exact integer sums and a prime-field witness."""
from ultra_check_17_enum import Graph,core,expected,hidden
from ultra_check_17_local import P,modular,simple,echelon,certify


def rank_test(k):
    G=Graph(k,False)
    left=['C'+str(i) for i in range(1,k+2)]+core(k)[:3*k][::-1]+core(k)[3*k:][::-1]
    x=[int(u==v) for u,v,c in G.E]
    hole='h'
    t=0
    levels={hole:0}
    moves={}
    for u in left:
        e=G.ids[u,hole]
        x[e]=1
        if G.E[e][2]:
            moves[u]=t
            t+=1
        hole=u
        levels[u]=t
    assert t==2*k+3 and set(levels.values())==set(range(t+1))
    D=modular(G,x)
    assert {h[1:]:a for h,a in D.items() if h[0]=='f'}=={
        (v,j):D['f',v,j] for v,j in levels.items()}
    assert {h[1:]:a for h,a in D.items() if h[0]=='q'}=={
        (v,j):D['q',v,j] for v,j in moves.items()}
    assert all(a in (1,P-1) for a in D.values())
    print('rank-only witness',k,len(levels),len(moves),2*t+1)


def small(seed):
    G=Graph(2,True)
    x=[1+(j+seed)%5 for j in range(len(G.E))]
    for i in (1,2):
        for w in ('X','Y'):
            x[G.ids['Z'+str(i),w+str(i)]]=(i+2)*x[G.ids['X'+str(i),w+str(i)]]
    return G,x


def exact(G,x):
    cnt,D,_=G.enumerate(x)
    assert set(cnt)==expected(2,True)
    assert {key:a%P for key,a in D.items() if a%P}==modular(G,x)
    return {key:a for key,a in D.items() if a}


def scope():
    G,x=small(1)
    old=expected(2,False)
    missing=('f','C4',3)
    assert set(exact(G,x))==old-{missing}
    certify(G,x,old-{missing})
    assert G.E[1]==('Y1','Y1',0)
    x[1]+=1
    A=exact(G,x)
    assert set(A)==old and A[missing]==115200
    certify(G,x,old)
    print('one extra old coordinate',missing,A[missing])
    G,x=small(4)
    assert set(exact(G,x))==old
    certify(G,x,old)
    for i in (1,2):
        x[G.ids['Z'+str(i),'X'+str(i)]]+=1
    A=exact(G,x)
    loss={('q','C4',1),('f','C3',1)}
    assert set(A)==(old-loss)|hidden(2)
    print('two losses',sorted(loss),'three gains',sorted((key,A[key]) for key in hidden(2)))
    G=Graph(2,True)
    x=G.assignment()
    assert (len(G.E),G.ids['Z1','X1'],G.ids['Z2','X2'])==(48,44,46)
    for i in (0,1,2):
        if i:
            x[G.ids['Z'+str(i),'X'+str(i)]]+=1
        A=exact(G,x)
        assert set(A)==(old if i<2 else expected(2,True))
        certify(G,x,set(A))
        print('two single edits',i,'visible',len(A),'target',A.get(('f','h',2),0))


if __name__=='__main__':
    scope()
    for k in range(2,9):
        rank_test(k)
