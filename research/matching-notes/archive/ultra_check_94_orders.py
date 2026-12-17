"""Exhaust local order types. No access to graph-search or manuscript code."""
from itertools import product,permutations
from collections import Counter

# a = entry to extra visit, e = its exit gap, b,c = entry,exit of MM.
def merge(missing,x=0,y=0):
    names="aebc"
    if x==y==4:
        yield ()
        return
    if x<4:
        for rest in merge(missing,x+1,y):
            yield (((0,x),),)+rest
    if y<4:
        for rest in merge(missing,x,y+1):
            yield (((1,y),),)+rest
    if x==y and x<4 and names[x] in ("e",missing):
        for rest in merge(missing,x+1,y+1):
            yield (((0,x),(1,y)),)+rest


def orders(missing):
    report=Counter()
    names="aebc"
    for m in merge(missing):
        report["two"]+=1
        loc={x:i for i,layer in enumerate(m) for x in layer}
        def leq(u,v):
            (i,x),(j,y)=u,v
            if i==j:
                return x<=y
            return loc[int(i>j),x]<=loc[int(i<j),y]
        W=list(product(range(3),range(4)))
        if any(leq(u,v) and leq(v,w) and not leq(u,w) for u,v,w in product(W,repeat=3)):
            continue
        report["three"]+=1
        pos=lambda u:sum(leq(v,u) for v in W)
        a,e,b,c=[pos((1,x)) for x in range(4)]
        sign=lambda z: 1 if z<a or e<z<b else -1 if z>c else 0
        eligible=[]
        for r in (0,2,3):
            left,t,right=sorted(pos((s,r)) for s in range(3))
            if not left<t<right:
                assert names[r]==missing
                report["constant"]+=1
                continue
            assert t==pos((1,r))
            lo,hi=sign(left),sign(right)
            if lo>=0 and hi<=0 and (lo or hi) and (r!=0 or hi==0):
                eligible.append(names[r])
        assert any(v!=missing for v in eligible)
        if not missing:
            assert len(eligible)>=2
        if "b" in eligible and "a" not in eligible and sign(max(pos((s,2)) for s in range(3)))==0:
            if pos((0,0))==pos((1,0)):
                continue
            assert sign(max(pos((s,0)) for s in range(3)))==1
            assert max(pos((s,0)) for s in range(3))<min(pos((s,2)) for s in range(3))
            assert e<min(pos((s,2)) for s in range(3))
            report["middle"]+=1
    return dict(report)


def words(objects):
    # Weak total orders by ranks, including equalities.
    for v in product(range(objects),repeat=objects):
        if set(v)==set(range(max(v)+1)):
            yield v


def gate_checks():
    # Necessary conditions only, for two conflicting relative signs. 0=z, 1=gA,
    # 2=gE, 3=h. E signs +,-. A signs +,+ at the common contacts.
    # x,y denote the positions of these four physical edges on the two axes.
    cnt=Counter()
    for x,y in product(list(words(4)),repeat=2):
        if not x[1]<x[2]:
            continue
        if any((x[i]==x[j])!=(y[i]==y[j]) for i,j in product(range(4),repeat=2)):
            continue
        cnt["order"]+=1
        if not (x[1]<=x[0] and y[1]<=y[0] and x[2]<=x[0] and y[0]<=y[2]):
            continue
        cnt["first gates"]+=1
        # h is the E-gate of gA, so signs E on gA force its position.
        if not (x[3]<=x[1] and y[1]<=y[3]):
            continue
        # A gate used on both axes in agreement cannot be an E gate
        # used there in opposition. gE=h would put gA after gE in x.
        if x[1]==x[3] or x[2]==x[3]:
            continue
        # The E-visit of gA cannot cross the strict visit of z.
        if not y[3]<y[0]:
            continue
        cnt["third gate"]+=1
        # h lies between gA and z in y. A therefore puts h in that same
        # ordinary component. If h were earlier in x it would need a neutral
        # repeat. Enumerate which axis may be central and whether h lies in U.
        for A,E in product(("outer","x","y"),repeat=2):
            if "outer" not in (A,E):
                continue
            for inside in (False,True):
                if E=="outer" and not inside:
                    continue   # boundary avoidance for the other outer path
                if x[3]<x[1] and (A=="x" or A=="outer" or inside):
                    continue
                cnt["survive"]+=1
    assert not cnt["survive"]
    return dict(cnt)


def quadrants():
    # Assign the sign on each of the four sides of each centre.
    # At least one strict side each. A nonzero product pi exists if some
    # quadrant is strict. Check propagation with only the relevant inequalities.
    total=0
    for hp,hm,vp,vm,pi in product((0,-1),(0,1),(0,-1),(0,1),(1,-1)):
        if not (hp or hm) or not (vp or vm):
            continue
        P={1:hp,-1:hm}
        Q={1:vp,-1:vm}
        for a,b in product((-1,1),repeat=2):
            if a*b!=-pi:
                continue
            poss=[]
            for outerP,outerQ in product((-1,0,1),repeat=2):
                if (outerP==0)!=(outerQ==0):
                    continue
                if outerP and outerP*outerQ!=pi:
                    continue
                # If outerQ=-a, monotonicity fixes the whole window at -a.
                # At a zero centre it is impossible; otherwise test product.
                if outerQ==-a and (not P[b] or P[b]*(-a)!=pi):
                    continue
                if outerP==-b and (not Q[a] or Q[a]*(-b)!=pi):
                    continue
                poss.append((outerP,outerQ))
            assert poss==[(0,0)]
            total+=1
    return total


if __name__=="__main__":
    for missing in ("","a","b","c"):
        print("missing",missing or "none",orders(missing))
    print("orders of gates",gate_checks())
    print("quadrant cases",quadrants())

