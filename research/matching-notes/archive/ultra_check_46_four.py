"""Cover candidates for a Petersen endpoint projection when |O|=4."""
from ultra_check_46_exact import *
from ultra_check_46_tree import crossing
from sys import argv
paths=[()]+[(a,) for a in (1,-1,2,-2)]+[(a,b) for a,b in product((1,-1,2,-2),repeat=2) if abs(a)!=abs(b)]
uses=lambda p:set(map(abs,p))
disjoint=[(a,b) for a,b in product(paths,repeat=2) if not uses(a)&uses(b)]
assert len(disjoint)==33
def obstructions(D):
    # Slot 1 is a surviving F edge of the Petersen block.
    for i,j in exc(D):
        h,=[t for t,e in enumerate(D) if crossing(D[i],e) and crossing(D[j],e)]
        a,b=D[h]
        side=((a<D[i][0]<b)==(a<D[j][0]<b))
        req= -1 if side else 1
        for W in product(*( [p for p in paths if 1 in p] if t==i else
                            [p for p in paths if req in p] if t==j else
                            [(),(2,),(-2,)] for t in range(len(D)))):
            if next((s for p in W for s in p if abs(s)==2),2)<0:continue
            yield i,j,W
def arrangements(D,i,j):
    (a,b),(x,y)=D[i],D[j]
    for e,f in [((a,b),(x,y)),((a,x),(b,y)),((a,y),(b,x))]:
        for u,v in disjoint:yield e,f,u,v
def test(D,i,j,W,S,T):
    g=Model(D);base=[g.path(e,p) for e,p in zip(D,W)]
    start=S['open']
    g.run(base,[],S)
    if S['open']==start:return
    for e,f,a,b in arrangements(D,i,j):
        if all(not uses(W[t]) & (uses(a)|uses(b)) for t in range(len(D)) if t not in (i,j)) and sum(bool(W[t]) for t in range(len(D)) if t not in (i,j))<=1:
            T['real']+=1;continue
        H=Model(D)
        A=[H.path(y,z) for y,z in zip(D,W)]
        repair=[H.path(e,a),H.path(f,b)]
        old=T['open']
        H.run(A,[((i,j),repair)],T)
        if T['open']>old:
            yield (D,i,j,W,e,f,a,b)
def run(k):
    S=Counter();T=Counter();open_cases=[]
    for z,D in enumerate(shapes(k)):
        for i,j,W in obstructions(D):
            for o in test(D,i,j,W,S,T):
                if len(open_cases)<3:print('pending',o,flush=True)
                open_cases.append(o)
        print('k',k,z,'base',dict(S),'repair',dict(T),flush=True)
    return open_cases
if __name__=='__main__':
    for k in map(int,argv[1:]):run(k)
