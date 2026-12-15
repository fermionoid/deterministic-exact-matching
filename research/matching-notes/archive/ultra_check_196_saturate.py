"""Construct and check every extension by one missing coloured edge."""
from itertools import product


def build(q,short):
    assert q%2 == 0 and q>=4
    if not short:
        assert q>=16 and q%12==4
    scale=1 if short else 3
    n=3*q
    root=range(n)
    target=n//2
    half=q//2
    inv=pow(scale,-1,q)
    sig=[0]*n
    for g in range(2,q):
        sig[3*g]=1 if g%2==0 else -1
    E=set()
    for x in root:
        for step in ([0,sig[x]] if sig[x] else [0]):
            for c,b in product(range(2),range(3)):
                E.add((x,3*((x//3+c+step*scale)%q)+b,c))
    assert len(E)==8*n-12 < n*n
    if not short:
        assert len({(x,y) for x,y,c in E})==len(E)
    # Each true edge has its prescribed contribution to normalized displacement.
    assert sig.count(1)==sig.count(-1)==half-1
    assert all((inv*(y//3-x//3-c))%q in (0,sig[x]%q) for x,y,c in E)
    assert (-target*inv)%q==half
    # The two distinguished permutation matchings and the length of their orbit.
    z=0
    seen=set()
    for _ in root:
        assert z not in seen and (z,z,0) in E
        seen.add(z)
        g,a=divmod(z,3)
        v=3*((g+1)%q)+(a+int(g==q-1))%3
        assert (z,v,1) in E
        z=v
    assert z==0 and len(seen)==n

    def extend(x,y,c):
        a,b=x//3,y//3
        delta=(b-a)%q
        d=(inv*(delta-c))%q
        assert d
        u=half-d
        level=(scale*d-delta+c)//q
        if short:
            assert level in (0,1)
        else:
            assert level in (0,1,2)
        # Mark a prescribed group transition, leaving its right vertex free.
        trips=[[] for _ in range(q)]
        use=[True]*n
        use[x]=False
        flow=[0]*q
        for j in range(delta):
            flow[(a+j)%q]+=1
        if u:
            sign=1 if u>0 else -1
            special=[z for z in root if z!=x and sig[z]==sign]
            if not short and level==1:
                special=[z for z in special if z//3%4 in (2,3)]
            assert len(special)>=abs(u)
            for z in special[:abs(u)]:
                use[z]=False
                g=z//3
                trips[(g+sign*scale)%q].append((z,0))
                start=g if sign==1 else g-scale
                for j in range(scale):
                    flow[(start+j)%q]+=sign
        for g in range(q):
            left=[z for z in range(3*g,3*g+3) if use[z]]
            t=(3+scale)//2-level-flow[g]
            assert 0<=t<=len(left)
            for j,z in enumerate(left):
                red=int(j<t)
                trips[(g+red)%q].append((z,red))
        M=[(x,y,c)]
        for g,trip in enumerate(trips):
            right=[v for v in range(3*g,3*g+3) if v!=y]
            assert len(trip)==len(right)
            M.extend((z,v,color) for (z,color),v in zip(trip,right))
        return M

    checked=0
    all_nodes=set(root)
    for e in product(root,root,range(2)):
        if e in E:
            continue
        M=extend(*e)
        assert M[0]==e and all(f in E for f in M[1:])
        assert len(M)==n and {x for x,y,c in M}==all_nodes=={y for x,y,c in M}
        assert sum(c for x,y,c in M)==target
        checked+=1
    assert checked==2*n*n-len(E)
    print("step",scale,"q",q,"n",n,"target",target,"edges",len(E),"extensions",checked)


if __name__=="__main__":
    for s in (4,6,8,12,16):
        build(s,True)
    for s in (16,28,40):
        build(s,False)

