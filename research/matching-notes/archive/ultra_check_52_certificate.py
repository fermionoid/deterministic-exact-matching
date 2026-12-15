"""A standalone integer certificate. Only two of the three price inequalities hold."""
from collections import Counter
from itertools import combinations
V=set(range(16))
E=[(0,1),(2,3),(4,5),(6,11),(7,12),(8,13),(9,14),(10,15),(1,2),(3,4),(0,5),
   (0,2),(0,6),(1,6),(1,10),(2,7),(3,7),(3,8),(4,11),(4,14),(5,11),(5,14),
   (6,7),(8,9),(9,10),(11,13),(12,14),(12,15),(13,15)]
X=set(range(8));F=set(range(3,8));Y=F|{8,9,10}
Z=[{5,13,15,19,20,24,27},{12,14,16,18,23,26,28},{11,17,21,22,24,25,27}]
marks={8,9,10,13,16,20,21,25,26,27,28}
u=[0]*8+[1]*3+[9,7,-1,-1,5,-5,-5,0,6,-6,0,3,0,0,-3,0,-3,0]
v=[0]*11+[1,-1,1,0,-5,0,6,0,-5,2,0,1,0,0,5,0,6,0]
bags=[{0,1,6},{2,3,7},{8},{9},{10},{4,5,11},{12},{13},{14},{15}]
def tag(M):return len(M&marks)%2
def cost(M):return sum(u[j] for j in M),sum(v[j] for j in M)
def pm(R):
    if not R:yield set();return
    a=min(R)
    for j,(x,y) in enumerate(E):
        if a==x and y in R:
            for M in pm(R-{x,y}):yield M|{j}
def route(i,W,x):
    S=Z[i]
    out=[x]
    while True:
        w=[j for j in S if x in E[j]]
        if not w:break
        j,=w
        x=sum(E[j])-x;out.append(x)
        if x in out[:-1]:raise AssertionError('loop')
        W,S=S,W
    return out
def cut(W):return {j for j,(x,y) in enumerate(E) if (x in W)!=(y in W)}
def val(b,D):return sum(b[e] for e in D)
def run():
    rows=list(pm(V))
    assert X in rows and Y in rows and len(rows)==53
    assert (cost(X),tag(X),cost(Y),tag(Y))==((0,0),0,(3,0),1)
    for A in rows:
        if A in [X,Y]:continue
        a,b=cost(A)
        assert a>=3*tag(A) and a+b>3*tag(A)
    assert set.union(X,Y,*Z)==set(range(len(E)))
    H=[(2*i,2*((i+1)%3)+1) for i in range(3)]
    for i,M in enumerate(Z):
        P=F|{8+i,(i-1)%3}
        assert M in list(pm(V-set(H[i]))) and tag(M)==tag(P)==1
        assert cost(M)==(1,[-1,-1,19][i]) and cost(P)==(1,0)
        A=route(i,F,2*((i+1)%3));B=route(i,F,2*i+1)
        assert A[-1]==2*((i-1)%3) and B[-1]==2*((i-1)%3)+1
        assert (len(A)+len(B)-4)//2+len(M&F)==len(F)
        print('row',i,'A,B',A,B,'price',cost(M))
    for i,j in combinations(range(3),2):
        assert route(i,Z[j],H[j][0])[-1]==H[i][1]
    b=Counter([0,1,2])
    for M in Z:b.update(M)
    d=b+Counter({j:3 for j in X})
    assert all(sum(d[j] for j,e in enumerate(E) if x in e)==6 for x in V)
    assert val(d,marks)%2==1
    J=[R for R in rows if R<=set(d)]
    seen=[]
    tight=[]
    for t in range(1,1<<16):
        if not t&1 and t.bit_count()%2:  # shore avoiding 0
            W={x for x in V if t>>x&1}
            D=cut(W)
            assert val(d,D)>=6
            if val(d,D)==6:
                assert len(X&D)==1
                J=[R for R in J if len(R&D)==1]
                if 1<len(W)<15:tight.append(W)
            for T in (W,V-W):
                if len(F&D)!=1 or T&set(range(6)) not in [{0,1},{2,3},{4,5}]:continue
                seen.append((sum(len(M&D) for M in Z),len(D),tuple(sorted(T)),sorted(D)))
    assert len(seen)==480 and min(seen)[:2]==(3,6)
    assert sum(m==3 for m,h,S,D in seen)==4
    assert all(h>=6 for m,h,S,D in seen)
    assert len(J)==11 and all(not tag(R) for R in J)
    assert all(val(d,cut(T))==6 for T in bags)
    print('rows',len(rows),'face rows',len(J),'tight nontrivial',len(tight))
    print('eligible cuts',len(seen),'minimum cuts',sorted(seen)[:4])
    proj={x:i for i,T in enumerate(bags) for x in T}
    def image(j):return tuple(sorted(proj[x] for x in E[j]))
    P=[(j,j+5) for j in range(5)]+[tuple(sorted((j,(j+1)%5))) for j in range(5)]+[tuple(sorted((j+5,5+(j+2)%5))) for j in range(5)]
    assert {image(j) for j in d if len(set(image(j)))==2}==set(P)
    weights=[sum(b[j] for j in b if image(j)==h) for h in P]
    assert weights==[0,0,1,0,0,2,1,1,2,1,1,1,1,2,2]
    K=cut(set.union(*bags[:5]))
    assert val(d,K)==16 and all(len(M&K) in [1,5] for M in J)
    assert all(len({image(j) for j in M if len(set(image(j)))==2})==5 for M in J)
    assert len({frozenset(image(j) for j in M if len(set(image(j)))==2) for M in J})==6
    print('b projected',weights,'spokes d,degree',val(d,K),6)
if __name__=='__main__':run()
