"""A direct sqrt(m) lower bound for pinning, with pi(1)=m and a single orbit."""
from itertools import product
from ultra_check_158_counter import valid,sign,orbit
def test(b):
    d=4*b;L=4*d+1
    natural=[];Q=[];levels={};blocks=[]
    for j in range(b):
        V=[(j,'u',a) for a in range(6)]
        A=[(j,'a',a) for a in range(1,L)]
        B=[(j,'b',a) for a in range(1,L)]
        blocks.append(V)
        natural += [A[0]]+V[:5]+A[1:]+[B[0],V[5]]+B[1:]
        Q+= [V[1],V[5],V[0],V[2]]+A+[V[3],V[4]]+B
        for u in V:levels[u]=0
        for e in A+B:levels[e]=e[-1]
    natural.insert(0,natural.pop(-2))
    idx={v:i for i,v in enumerate(natural)}
    m=len(idx);assert m==b*(32*b+6)
    P=[-1]*m
    for u,v in zip(Q,Q[1:]+Q[:1]):
        P[idx[u]]=idx[v]
    orbit(P)
    zero=set()
    for i,u in enumerate(natural):
        for j in [P[i],P[i]+1]:
            if j>=m:continue
            v=natural[j];t=(levels[v]-levels[u])%L
            assert t<=4
            if t==0:zero.add((u,v))
    assert zero=={(V[x],V[y]) for V in blocks for x,y in [(0,2),(0,3),(1,5),(2,0),(3,4),(4,5),(5,0),(5,1)]}
    signs=set()
    for bits in product((0,1),repeat=b):
        D={idx[V[a]] for V,t in zip(blocks,bits) for a in ((0,3,4,5) if t else (0,1,2,5))}
        X=[i for i in range(m) if i not in D]
        assert valid(P,X) and sum(P[i]-i for i in X)==2*b
        signs.add(sign([P[i]for i in X])*(-1)**sum(bits))
    assert len(signs)==1
    print('direct pin test b,m,t,ell,solutions',b,m,m-d,2*b,2**b)
if __name__=='__main__':
    for b in range(1,9):test(b)
