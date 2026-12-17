"""Exact checks for block selection and opposite order on a shared path.
All vertex weights are in units of 1/U. Large vertex runs are represented
by their endpoints and lengths.
"""
from random import Random

U = 12*10**11
D = 3
q = U//10**5
lam = q*q//(4*D*U)
assert q*q == lam*(4*D*U) and lam == 10 and 4<lam


def reverse():
    # Bidirected z_0,...,z_q with zero cost. Each extreme has a private
    # route to the other extreme via U internal vertices. Each private
    # vertex has outgoing cost -1 unit, and every vertex mass is one.
    assert 2*U+q+1<=D*U
    # All simple cycles except two-arc returns use exactly one or two
    # private paths. The two negative circles of lowest mass have
    # equal mass, both selecting the common segment as first block.
    m=U+q+1
    assert m+q//8 < 2*U+2
    assert 2*q<=64*q
    # I_C is [0,q) in increasing order, or (0,q] in decreasing order.
    assert 1<q//2 and q-1>=lam
    L_step=lam//2
    t=1
    t2=7
    o=L_step
    assert t<o<t2<q
    assert t//L_step < t2//L_step
    # T uses the landmark, so its direction is always increasing.
    assert o-t<=q//8 and 2*(o-t)<=64*q
    for direction in (1,-1):
        gap1=(q-t) if direction==1 else t
        gap2=(q-t2) if direction==1 else t2
        # Block J starts at the corresponding extreme and has q edges,
        # one of zero cost, q-1 of cost -1.
        assert gap1+q>=q and 2*gap1+q+1<=64*q
        # Go o -> t2 on L, then t2 -> b in I_C J; repeats allowed.
        assert 2*(t2-o)+2*gap2+q+1<=128*q
        assert 2*130*q<=U//8
        if direction==-1:
            assert gap2>gap1
    print("bidirected segment",q,"vertices",2*U+q+1,
          "candidates",(q+L_step-1)//L_step,"reversed entry",t,o,t2)


def blocks():
    # Adversarial clustered values of c, with a constant block mass q.
    rng=Random(6505)
    results=[]
    for run in range(12):
        n=200001+run
        mu=[q]*n
        count=(1,7,300,9000,40000,80000)[run%6]
        total=n*q-U
        for _ in range(count):
            j=rng.randrange(n) if run<6 else rng.randrange(n//4)
            mu[j]+=total//count
        assert sum(mu)<=2*n*q-U
        # Rotate the circle. Check all starting positions by a moving sum.
        width=sum(mu[-200:])
        bad_forward=bad_back=good=0
        for i in range(n):
            prev=width+mu[i]
            pair=mu[i]+mu[(i+1)%n]
            bad_forward+=pair>64*q
            bad_back+=prev>U//8
            good+=(pair<=64*q and prev<=U//8)
            width+=mu[i]-mu[i-200]
        assert good
        assert bad_forward*64<=12*n and bad_back*U<=8*201*6*q*n
        results.append(good)
    print("block profiles",len(results),"fewest admissible positions",min(results))


if __name__=="__main__":
    reverse()
    blocks()
