"""Tests of permutation covers of the 24-edge obstruction. No label is presumed."""
from itertools import permutations
from ultra_check_26_witness import both,allpm
E=[(2*i,2*i+1) for i in range(7)]+both
F={0,1,2}
T=set(range(7))|{7,8,9,10,11,16}
L=sorted(set(range(len(E)))-T)
P=allpm(7,E)
bad=[x for x in P if not F<=x]
def cyclic(v,d):return tuple((i+v)%d for i in range(d))


def cover(d,perms):
    A=[[] for _ in range(14*d)]
    for e,(u,v) in enumerate(E):
        for i,j in enumerate(perms.get(e,tuple(range(d)))):
            a=u*d+i;b=v*d+j
            A[a].append((b,e*d+i))
            A[b].append((a,e*d+i))
    return A


def test(d,perms):
    A=cover(d,perms)
    pm=(1<<(7*d))-1
    Fmask=(1<<(3*d))-1
    piv={}
    count=0
    def search(U,z):
        nonlocal count
        if not U:
            if z&Fmask==Fmask:return 1
            count+=1
            row=((z&~pm)<<1)|1
            while row>1:
                j=row.bit_length()
                if j not in piv:
                    piv[j]=row
                    return 1
                row^=piv[j]
            return int(row==0)
        v=(U&-U).bit_length()-1
        U^=1<<v
        for u,e in A[v]:
            if U>>u&1:
                a=search(U^(1<<u),z|(1<<e))
                if a!=1:return a
        return 1
    res=search((1<<(14*d))-1,0)
    return res,count


def traces():
    # Ordered, oriented non-tree edges around each bad alternating cycle.
    rows=[]
    for x in bad:
        a={v for e in x if e>=7 for v in E[e]}
        y=min(a)
        row=[]
        while a:
            e=next(e for e in x if y in E[e])
            u,v=E[e];a.remove(u);a.remove(v)
            if e in L:row.append((e,1 if y==u else -1))
            y=(u+v-y)^1
            if y not in a:break
        assert not a and row
        rows.append(row)
    return rows


def covers(d,cyc=False):
    # Root M and full preimage of F. Every base bad circle must have one orbit.
    assert len(T)==13
    conn={0}
    for _ in T:
        for e in T:
            if conn.intersection(E[e]):conn.update(E[e])
    assert len(conn)==14
    rows=traces()
    order=[21,18,23,13,12,14,20,19,17,15,22]
    assert set(order)==set(L)
    perms=[cyclic(i,d) for i in range(d)] if cyc else list(permutations(range(d)))
    inv={p:tuple(p.index(i) for i in range(d)) for p in perms}
    applied={}
    tests=[[r for r in rows if max(order.index(e) for e,z in r)==j] for j in range(len(order))]
    def ok(r):
        t=0
        for _ in range(1,d):
            for e,z in r:
                p=applied[e];t=(p if z==1 else inv[p])[t]
            if not t:return False
        return True
    count=[0,0,0]
    def walk(j):
        if j==len(order):
            result,t=test(d,applied)
            count[0]+=1
            count[1]+=result
            count[2]=max(count[2],t)
            if result and count[1]<=2:print('feasible',d,applied)
            return
        e=order[j]
        for p in perms:
            applied[e]=p
            if all(ok(r) for r in tests[j]):walk(j+1)
    walk(0)
    print('degree, cyclic, candidates, feasible, maximum rows tested',d,cyc,*count,flush=True)
    return count


if __name__=='__main__':
    assert covers(2)[:2]==[2,0]
    assert covers(3)[:2]==[1104,0]
