"""Sharp four-chord gap with finite costs in both questions."""
from ultra_check_46_tree import exc
from itertools import combinations

D=[(j,(j+1)%8) for j in range(8)]
F=[(8,9)]
M=[(0,2),(4,6),(1,5),(3,7)]
E=D+F+[(0,8),(2,9),(4,8),(6,9),(1,5),(3,7),(0,2)]
def pm(V,start):
    if not V:yield set();return
    x=min(V)
    for j in range(start,len(E)):
        a,b=E[j]
        if x in (a,b) and a in V and b in V:
            for z in pm(V-{a,b},start):yield z|{j}
def tag(z):return len(z&{9,10,14})%2
def price(z):return int(15 in z)
def check():
    assert exc(M)==[(0,1)]
    P=list(pm(set(range(10)),0))
    print('full PMs',[(sorted(z),tag(z),price(z)) for z in P])
    assert min(price(z) for z in P if tag(z))==1
    Q=[[z for z in pm(set(e)|{8,9},8) if tag(z)==t] for e,t in zip(M,(0,0,0,1))]
    assert all(min(map(price,R))==0 for R in Q)
    b=min(price(z) for z in pm({0,2,4,6,8,9},8) if not tag(z))
    prime=min(price(z)+price(t) for z in Q[0] for t in Q[1] if 8 in z|t)
    print('a,b,b_prime',[min(map(price,R)) for R in Q],b,prime)
    assert b==prime==1
if __name__=='__main__':check()
