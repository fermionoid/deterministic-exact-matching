"""Contract all but one of the eight odd arcs of a candidate terminal block."""
from ultra_check_46_four import *
def gen(U):
    if not U:yield [];return
    for j in range(1,len(U)):
        for T in gen(U[1:j]+U[j+1:]):yield [(U[0],U[j])]+T
def models(l):
    for t in [0,1,3]:
        for x in range(t,t+2*l+1):
            def pos(a):return a if a<t else x if a==t else a+2*l
            K=[(pos(a),pos(b)) for a,b in [(0,2),(4,6),(1,5),(3,7)]]
            for J in gen([u for u in range(t,t+2*l+1) if u!=x]):
                D=K+J
                if not tree(D):continue
                for slots in product((0,2,-2),repeat=l+1):
                    if next((s for s in slots if s),2)<0:continue
                    W=[(1,),(1,),(),()]+[(s,) if s else () for s in slots[1:]]
                    if slots[0]:
                        idx={0:0,1:2,3:3}[t]
                        W[idx]=(slots[0],)+W[idx]
                    yield D,W
def core(k):
    S=Counter();T=Counter();miss=Counter();U=Counter()
    for D,W in models(k-4):
        g=Model(D)
        A=[g.path(e,p) for e,p in zip(D,W)]
        old=S['open'];g.run(A,[],S)
        if S['open']==old:continue
        for e,f,a,b in arrangements(D,0,1):
            # Any obstruction for this new assignment needs some F edge
            # used by exactly two paths. Slot 1 is now used at most once.
            if sum(2 in uses(p) for p in [a,b]+W[2:])!=2:
                T['slot']+=1;continue
            H=Model(D)
            A=[H.path(y,z) for y,z in zip(D,W)]
            pair=[H.path(e,a),H.path(f,b)]
            old=T['open'];H.run(A,[((0,1),pair)],T)
            if T['open']>old:
                miss[(D[0]==e,D[1]==f)]+=1
                cand=[t for t,p in enumerate(W) if 2 in uses(p)]
                if len(cand)!=2 or tuple(cand) not in exc(D):
                    U['notpair']+=1
                    if U['notpair']==1:print('unclassified',D,W,e,f,a,b,exc(D),flush=True)
                    continue
                i,j=cand
                U['shared' if i<2 else 'separate']+=1
                for f1,f2,c,d in arrangements(D,i,j):
                    if all(sum(r in uses(q) for q in [c,d]+[w for t,w in enumerate(W) if t not in (i,j)])!=2 for r in [1,2]):
                        U['slot']+=1
                        continue
                    H=Model(D)
                    A=[H.path(y,z) for y,z in zip(D,W)]
                    pair=[H.path(e,a),H.path(f,b)]
                    pair2=[H.path(f1,c),H.path(f2,d)]
                    old=U['open']
                    H.run(A,[((0,1),pair),((i,j),pair2)],U)
                    if U['open']>old and U['open']<=2:
                        print('still pending',D,W,e,f,a,b,c,d,f1,f2,exc(D),flush=True)
    print('reduced',k,S,T,miss,U,flush=True)
if __name__=='__main__':
    for k in map(int,argv[1:]):core(k)
