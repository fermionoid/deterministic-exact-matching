"""Independent exhaustive audit of the 9-track reduction and frozen integers.
Pure Python. Imports no main program. Keeps old cuts and all discarded contacts.
"""
from collections import Counter,defaultdict
from itertools import combinations,product
from pathlib import Path
import json

def ok(x):
    if not x:raise ValueError("check failed")

def rank_words():
    # Each contact is temporarily numbered by position in its OWN row.
    for T in product(('0011','0101','0110','1001','1010','1100'),repeat=3):
        words=[]
        for i in range(9):
            V=[j for j in range(9) if j!=i]
            indeg={(j,a):a for j in V for a in (0,1)}
            for j,t in combinations(V,2):
                key=(j<i)+(t<i)
                pos=[0,0]
                for b in map(int,T[key]):
                    indeg[(j,t)[b],pos[b]]+=pos[1-b]
                    pos[b]+=1
            if sorted(indeg.values())!=list(range(16)):break
            words.append(sorted(indeg,key=indeg.get))
        if len(words)==9:yield T,words

def perm(L):
    if not L:yield ();return
    for j,v in enumerate(L):
        for w in perm(L[:j]+L[j+1:]):yield (v,)+w
def patterns():
    # Reconstruct the index order in the unlabelled JSON stream.
    for U in [((1,2),),((1,),(2,))]:
        for V in [((-1,-2),),((-2,-1),),((-1,),(-2,))]:
            for tail in perm(U[1:]+V):
                a=(U[0],)+tail
                for m in range(1<<len(tail)):
                    yield tuple((g,(m>>(len(tail)-h))&1) for h,g in enumerate(a))
def shape_key(pattern,r):
    # use full tracks 2..6 (i.e. before trimming); or use 0..r-1.
    for i in (range(2,7) if r==9 else range(r)):
        row=[]
        for choices,rev in pattern:
            partners=list(range(i+1,r) if choices[0]>0 else range(i))
            if rev:partners.reverse()
            row += [(j,abs(u)-1) for j in partners for u in choices]
        ok(len(row)==2*r-2)
        yield tuple(row)
def old_to_shape(W,fliporder,back,ren):
    return [tuple((j,a^(fliporder if j<i else 0)^ren) for j,a in W[i][::-1 if back else 1]) for i in range(2,7)]
def cyclic(row):
    t=row.index(min(row))
    return row[t:]+row[:t]
def match(W,fliporder,index):
    # Try every joint reversal and global renaming. Use no theorem on runs.
    for back,ren in product((0,1),repeat=2):
        B=old_to_shape(W,fliporder,back,ren)
        key=tuple(map(cyclic,B))
        if key not in index:continue
        k,Q=index[key]
        off=[b.index(q[0]) for b,q in zip(B,Q)]
        ok(all(b[t:]+b[:t]==q for b,q,t in zip(B,Q,off)))
        return k,back,ren,B,off,Q
    raise ValueError("missing homogeneous order")
def bit(x,a):
    return (x>>a)&1
def oldpref(p,i,j,b,ren):
    return bit(p,(b^ren)+2*(i>j))
def normalized(p,ren,Q,off):
    # Reversal complements each old prefix, which cancels on re-anchoring.
    new={}
    for i,(row,t) in enumerate(zip(Q,off),2):
        first=oldpref(p,i,*row[0],ren)
        for l,(j,b) in enumerate(row):
            v=oldpref(p,i,j,b,ren)^first^int(t+l>=16)
            key=(i>j,b)
            if new.setdefault(key,v)!=v:raise ValueError("nonhomogeneous after moving cuts")
    return sum((new[0,a]^new[1,a])<<a for a in (0,1))

PAIRS=list(combinations(range(9),2))
def entry(i,j,a,orientation):
    return 4*PAIRS.index((min(i,j),max(i,j)))+2*a+(bit(orientation,a) if j<i else 0)

def full_arcs(W,fliporder,orientation,p,back,ren,Q,n):
    # Build a *physical* representative with 9 cycles, 72 Y edges, 144 vertices.
    # Contacts outside the retained subfamily are left in the expanded matchings.
    E={}
    for i,row in enumerate(W):
        q=[];vs=[]
        for j,a in row:
            b=a^(fliporder if j<i else 0)
            vs.append(entry(i,j,b,orientation))
            q.append(oldpref(p,i,j,b,0))
        for h,u in enumerate(vs):
            g=(h+1)%16
            E[i,h]=(u^1,vs[g],q[h]^q[g]^int(g==0))
        ok(sum(E[i,h][2] for h in range(16))%2==1)
    arcs=[]
    for i,row in enumerate(Q[:n],2):
        inds=[W[i].index((j,b^ren^(fliporder if j<i else 0))) for j,b in row if 2<=j<n+2]
        ok(len(inds)==2*n-2)
        for x,y in zip(inds,inds[1:]+inds[:1]):
            block=[]
            while x!=y:
                h=(x-back)%16
                u,v,c=E[i,h]
                if back:u,v=v,u
                block.append((16*i+h,u,v,c))
                x=(x+1-2*back)%16
            arcs.append(block)
    return arcs

def check_arc_certs(certs,patterns):
    # Separate validation including each shape not reached by canonicalization.
    ok(len(patterns)==76 and len(set(patterns))==76 and len(certs)==1216)
    H=Counter();F=Counter();total=0;maxmult=0;maxrow=0
    for idx,(n,S) in enumerate(certs):
        ok(type(n)==int and n in [4,5])
        H[n]+=1
        rowshape=patterns[idx//16]
        # incoming flip[0] is the high bit in the JSON pairing order.
        mask=(idx//4)%4;ori=mask//2+2*(mask%2);tags=idx%4
        E=[]
        for i,w in enumerate(shape_key(rowshape,n)):
            for h,(j,b) in enumerate(w):
                t,a=w[(h+1)%len(w)]
                c=(bit(tags,b) if j<i else 0)^(bit(tags,a) if t<i else 0)^int(h+1==len(w))
                E.append((entry(i,j,b,ori)^1,entry(i,t,a,ori),c))
        counts=Counter()
        for v,mu in S:
            ok(type(v)==type(mu)==int and 0<v<(1<<len(E)) and mu>0)
            deg=Counter();c=0
            for j,(x,y,l) in enumerate(E):
                if bit(v,j):
                    deg[x]+=1;deg[y]+=1;c+=l;counts[j]+=mu
            ok(c%2==0 and all(deg[x]==deg[x^1]==1 for x in deg))
        A=2*n-2
        ok(any(counts.values()))
        for i in range(n):ok(len({counts[h] for h in range(A*i,A*i+A)})==1)
        F[sum(not counts[i*A] for i in range(n))]+=1
        maxmult=max(maxmult,sum(mu for v,mu in S));maxrow=max(maxrow,max(mu for v,mu in S))
        total+=len(S)
    print('certs',H,'summands',total,'max sum',maxmult,'max single',maxrow,'number of zero tracks',F,flush=True)
def lift(arcs,S,n):
    cnt=[0]*144
    for v,mu in S:
        used=c=0
        while v:
            low=v&-v;v^=low
            for h,x,y,b in arcs[low.bit_length()-1]:
                cnt[h]+=mu
                ok(x!=y)
                p=(1<<x)|(1<<y)
                ok(not (p&used));used|=p;c+=b
        lo=used&LOW
        ok(lo+(lo<<1)==used and c%2==0)
    ok(any(cnt))
    for i in range(9):
        c=cnt[i*16:i*16+16]
        ok(len(set(c))==1 and (2<=i<n+2 or not c[0]))
LOW=sum(1<<i for i in range(0,144,2))
def main():
    A=list(patterns());C=json.loads(Path(__file__).with_name("two_contacts.json").read_text())
    check_arc_certs(C,A)
    index={}
    for k,shape in enumerate(A):
        Q=list(shape_key(shape,9))
        index[tuple(map(cyclic,Q))]=k,Q
    print('cyclic classes represented',len(index),flush=True)
    types=Counter();tested=Counter();used=set();total=0;sched=0
    for T,W in rank_words():
        sched+=1
        for fliporder in (0,1):
            k,back,ren,B,off,Q=match(W,fliporder,index)
            types[back,ren]+=1
            for p in range(16):
                kappa=normalized(p,ren,Q,off)
                for ori in range(4):
                    f=2*bit(ori,ren)+bit(ori,ren^1)
                    idx=16*k+4*f+kappa
                    n,S=C[idx]
                    arcs=full_arcs(W,fliporder,ori,p,back,ren,Q,n)
                    lift(arcs,S,n)
                    total+=len(S)
                    tested[n]+=1;used.add(idx)
    print('raw schedules',sched,'(reverse,rename)',types,'raw case counts by n',tested,
          'expanded PMs',total,'distinct certs used',len(used))
    ok(sched==152 and sum(tested.values())==19456)
if __name__=='__main__':main()
