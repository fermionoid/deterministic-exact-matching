"""Red-blue examples separating the original positive gap from the assignment gap."""
from operator import index
from collections import Counter
from check_mixed_first_gap import matchings


def build(h,L):
    h,L=map(index,(h,L))
    if not (1<=h and L>2*h):
        raise ValueError("need h>=1 and L>2h")
    inside=[-((i-1)//2) if i%2 else i//2 for i in range(1,2*L+1)]
    vals=[0]*(2*h+1)+inside+[-L]+list(reversed(inside))+[0]*(2*h)
    n=len(vals)
    center=2*h+2*L+1
    E=[(i,(i+1)%n) for i in range(n)]
    E.extend([(0,center)]+[(i,n-i) for i in range(1,2*h+1)])
    colors=[vals[i]+vals[j] for i,j in E[:n]]+[0]+[1]*(2*h)
    assert sum(vals)==L and n==4*h+2+4*L and set(colors)=={0,1}
    assert [w-vals[i]-vals[j] for (i,j),w in zip(E,colors)]==(
        [0]*n+[L]+[1]*(2*h))
    return n,E,colors


def verify(h,L):
    n,E,w=build(h,L)
    Q=matchings(frozenset(range(n)),dict(enumerate(E)))
    a=Counter(sum(w[i] for i in X) for X in Q)
    assert sorted(a)==[L]+[2*L+2*i for i in range(h+1)]
    assert a[L]==2 and a[2*L+2*h]==1
    # Double cover. One odd-odd and one even-even chord as directed
    # positions, then orient a path matching in each direction.
    (x,y),(s,t)=E[n+1:n+3]
    arcs=[(x,y),(s,t)]
    for i,j in ((y,s),(x,t)):
        v=[q for q in range(n) if q%2==1 and q!=i]
        u=[q for q in range(n) if q%2==0 and q!=j]
        tours=matchings(frozenset(u+v),
                        {k:(a,b) for k,(a,b) in enumerate(E[:n]) if i not in (a,b) and j not in (a,b)})
        assert len(tours)==1
        for k in tours[0]:
            a0,b0=E[k]
            if (i==y)==(a0%2==1):
                a0,b0=b0,a0
            arcs.append((a0,b0))
    assert sorted(a for a,b in arcs)==sorted(b for a,b in arcs)==list(range(n))
    wt={frozenset(e):z for e,z in zip(E,w)}
    assert sum(wt[frozenset(e)] for e in arcs)==2*L+2
    return n,len(Q),len(a)


if __name__=="__main__":
    for j in range(1,10):
        print(j,verify(j,2*j+1))
