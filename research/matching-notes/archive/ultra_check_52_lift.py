"""Lift possible projected Petersen data to actual minimal-size bags."""
from ultra_check_52_bags import *
def e(x,y):return tuple(sorted((x,y)))
def lifts(T,sp,E,M,R,F,extra=None):
    # Vertex q for a single circle vertex, vertex 6+v for residual F in each even-terminal bag v
    bags=[[i for i,x in enumerate(T) if x==v] for v in range(10)]
    for v in range(10):
        if F>>(v%5)&1:bags[v].append(6+v)
    if extra is not None:bags[extra].extend([16,17])
    V=set(sum(bags,[]))
    FF=[(6+j,11+j) for j in range(5) if F>>j&1]
    if extra is not None:FF.append((16,17))
    def choices(i):
        demand=[j for j in range(len(E)) if M[i]>>j&1]
        holes={2*i,2*((i+1)%3)+1}
        loc=[]
        for v,L in enumerate(bags):
            u=[j for j in demand if v in edge[E[j]]]
            nodes=set(L)-holes
            A=[]
            for w in permutations(sorted(nodes),len(u)):
                for internal in pms(nodes-set(w)):
                    if any(x<6 and y<6 and (x-y)%2 for x,y in internal):continue
                    A.append((dict(zip(u,w)),internal))
            if not A:return
            loc.append(A)
        for z in product(*loc):
            C=tuple(e(*(z[v][0][j] for v in edge[E[j]])) for j in demand)+sum((w[1] for w in z),())
            G=dict((x,y) for a,b in C for x,y in [(a,b),(b,a)])
            W=dict((x,y) for a,b in FF for x,y in [(a,b),(b,a)])
            x=G[2*((i+1)%3)]
            while x>=6:x=G[W[x]]
            if x==2*((i+2)%3):yield C
    for Z in product(*[list(choices(i)) for i in range(3)]):
        if all(cross(Z,i,j) for i,j in combinations(range(3),2)):yield V,FF,Z,bags
def cross(Z,i,j):
    def sym(C):return dict((x,y) for a,b in C for x,y in [(a,b),(b,a)])
    A,B=sym(Z[j]),sym(Z[i]);x=2*i
    while x in A:x=A[x];A,B=B,A
    return x==(2*((j+1)%3)+1)
from itertools import permutations
def pms(U):
    if not U:
        yield ()
        return
    x=min(U)
    for y in sorted(U-{x}):
        for rest in pms(U-{x,y}):yield ((x,y),)+rest
XX=[(0,1),(2,3),(4,5)]
YY=[(1,2),(3,4),(0,5)]
def cuts(V,FF,Z):
    D=sum(Z,())
    for j,(u,v) in enumerate(FF):
        for a in (u,v):
            for B in range(1<<len(FF)):
                if B>>j&1:continue
                W={a}|{y for k,p in enumerate(FF) if B>>k&1 for y in p}
                for x,y in XX:
                    S=W|{x,y}
                    m=sum((s in S)^(t in S) for s,t in D)
                    h={p for p in set(XX+YY+FF+list(D)) if (p[0] in S)^(p[1] in S)}
                    yield (m,len(h),tuple(sorted(S)),tuple(sorted(h)))
def search():
    cnt=Counter();examples=set()
    for T,sp in places():
        shape=tuple(sorted(Counter(T).values(), reverse=True))
        if max(shape)>2:continue
        for U in mult(sp):
            for state in config(T,sp,U):
                for V,F,Z,W in lifts(T,sp,*state[:4]):
                    L=sorted(cuts(V,F,Z))
                    typ=(shape,sum(U[:5]),L[0][0],L[0][1])
                    cnt[typ]+=1
                    if typ not in examples and L[0][0]==3:
                        examples.add(typ)
                        print('eg',typ,'T',T,'F',F,'rows',Z,'cuts',[t for t in L if t[0]==3])
                    if L[0][:2]==(3,6):return
    print(cnt)
if __name__=='__main__':search()
