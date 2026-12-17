"""Small sparse integer polynomial Pfaffian and independent per-position local parser."""
from ultra_check_79_descriptions import *
from functools import lru_cache

def roles(h):
    if h[0]=='leaf':return [h[1]]
    return roles(h[5])+roles(h[6])

def length(h):
    if h[0]=='leaf':return 0
    return len(roles(h))-1+length(h[5])+length(h[6])

class Reject(Exception):pass

def local(R,h,slot,edge):
    # Reads a single edge and template, never the other red positions.
    order=roles(h)
    D=(1<<(R.N+10))*(R.N+len(order)//2+2)**3
    last=D**length(h)
    z=0
    sig=1
    def owns(i):return i//2==slot
    def loc(i,d):
        if d>=len(R.anc[edge[i%2]]):raise Reject()
        return R.anc[edge[i%2]][d]
    def visit(x,start,top,idx):
        nonlocal z,sig
        ids=roles(x)
        i=ids[0]
        leaf=x[0]=='leaf'
        if owns(i):
            begin=loc(i,start)
            end=edge[i%2] if leaf else loc(i,x[1])
            if (begin,end,top,x[2]) not in R.table:raise Reject()
            mask,mark,_=R.table[begin,end,top,x[2]]
            z+=last*mask
            sig*=mark
            if leaf:
                if x[2]!=code(R.D[end],1<<end):raise Reject()
            else:
                m=R.merge(end,x[3],x[4])
                if m is None or m[0]!=x[2]:raise Reject()
                sig*=m[1]
        if leaf:return idx
        d=x[1]
        if d<start:raise Reject()
        left=roles(x[5])
        for j in ids:
            if owns(j):
                node=loc(j,d)
                child=loc(j,d+1)
                if R.children[node][int(j not in left)]!=child:raise Reject()
        for j in ids[1:]:
            if owns(i):z+=D**idx*loc(i,d)
            if owns(j):z-=D**idx*loc(j,d)
            idx+=1
        idx=visit(x[5],d+1,x[3],idx)
        return visit(x[6],d+1,x[4],idx)
    try:
        assert visit(h,0,0,0)==length(h)
    except Reject:
        return 0,0
    return sig,z

def sparse_pf(n,mat):
    @lru_cache(None)
    def pf(I):
        if not I:return {(0,0,0):1}
        total=Counter()
        for j in range(1,len(I)):
            if (I[0],I[j]) not in mat:continue
            sub=pf(I[1:j]+I[j+1:])
            for x,y,u,sig in mat[I[0],I[j]]:
                for (a,b,d),c in sub.items():
                    total[x+a,y+b,u+d]+=(-1)**(j+1)*sig*c
        return total
    return pf(tuple(range(n)))

def assigned(R,red,k,h,p):
    data={(a,e):local(R,h,a,e) for a in range(k) for e in red}
    D=(1<<(R.N+10))*(R.N+k+2)**3
    top=D**length(h)
    constant=par(roles(h))
    out=Counter()
    for positions in range(1<<k):
        mat=defaultdict(list)
        for j,e in enumerate(R.blue):
            mat[e].append((R.cost[R.n+j],(-(1<<j)*top)%p,0,1))
        for i,j in red:
            for a in bits(positions):
                sign,res=data[a,(i,j)]
                if sign:mat[i,j].append((R.cost[i]+R.cost[j],res%p,1,sign))
        for (x,y,d),c in sparse_pf(R.n,mat).items():
            if d==k and y%p==0:
                out[x]+=constant*(-1)**(k-positions.bit_count())*c
    return out

def full_check(n,blue,tree,red,k):
    R=Regions(n,blue,tree)
    hs=set()
    exact=Counter()
    Ps=(2,3,5,7,11,13)
    raw={p:Counter() for p in Ps}
    local_only={p:Counter() for p in Ps}
    for ordered in permutations(red,k):
        if len(set(sum(ordered,())))!=2*k:continue
        z=check(R,ordered)
        if not z:continue
        pm,desc,best=z
        for h,enc,sig,diff in desc:
            hs.add(h)
            loc=[local(R,h,i,e) for i,e in enumerate(ordered)]
            assert prod(v for v,_ in loc)*par(roles(h))==sig
            total=sum(v for _,v in loc)
            assert total==encode(R,ordered,diff,enc)
            for S,(score,true) in pm.items():
                err=encode(R,ordered,diff,enc-S)
                if err==0:exact[score]+=true*sig
                for p in Ps:
                    if err%p==0:raw[p][score]+=true*sig
    for h in hs:
        for p in Ps:
            for x,v in assigned(R,red,k,h,p).items():
                local_only[p][x]+=v
    for p in Ps:
        assert dict(+raw[p])==dict(+local_only[p]) and dict(-raw[p])==dict(-local_only[p])
    print('templates contributing',len(hs),'exact',dict(exact),
          'via per-position Pf',[(p,dict(a)) for p,a in local_only.items()])
    return exact,local_only

if __name__=='__main__':
    a,B=full_check(6,[(1,5),(3,5),(1,2),(0,3)],(((8,7),((9,5),(4,2))),(((6,1),3),0)),[(0,4),(3,5)],2)
    assert a[0]==2 and B[2][0]==B[7][0]==0 and B[3][0]==2
    a,B=full_check(4,[(2,3),(1,3),(0,1),(1,2),(0,3),(0,2)],(((((1,5),6),(3,9)),8),(4,(7,(0,2)))),[(1,2)],1)
    assert a[180]==1 and B[2][180]==B[7][180]==0
    a,B=full_check(4,[],((0,2),(1,3)),[(0,1),(2,3),(0,2),(1,3)],2)
    assert a[0]==4 and all(b[0]==4 for b in B.values())
    a,B=full_check(6,[(1,5),(3,5),(1,2),(0,3)],(((8,7),((9,5),(4,2))),(((6,1),3),0)),list(combinations(range(6),2)),2)
    assert a[0]==24
