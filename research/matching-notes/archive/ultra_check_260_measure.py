"""Exact conflict counting through rank-one measurement outcomes."""
from ultra_check_259_verify import parse,dot
from itertools import permutations,product
from fractions import Fraction as F
from collections import Counter
from math import isqrt

def same(a,b):return a[0]==b[0] or a[1]==b[1]

def pair_formula(n,d,P,order,full=False):
    slots=[[e for e in P if e[2]==j] for j in order]
    assert all(len(S)==d for S in slots)
    prob={(a,b):F(dot(u,v)**2,dot(u,u)*dot(v,v)) for a,u in P.items() for b,v in P.items()}
    for S in slots:
        assert all(sum(prob[a,b] for b in S)==1 for a in P)
    total=F(0)
    for i,S in enumerate(slots):
        for a in S:
            z={a:F(1,d)}
            acc=F(0)
            for j,T in enumerate(slots[i+1:],i+1):
                z={b:sum(y*prob[c,b] for c,y in z.items()) for b in T}
                for b in T:
                    if not same(a,b):continue
                    assert prob[a,b]==0
                    # Norm of off-diagonal pinching squared:
                    # tau(P_a)-tau(Phi(P_a)^2) = (1-sum |<a,c>|^4)/d
                    # acc is the sum of the previous square roots times 1/sqrt(d),
                    # rounded down to 12 decimal places in rational arithmetic.
                    assert z[b]<=acc
                    total+=z[b]
                d2=(1-sum(prob[a,c]**2 for c in T))/d**2
                acc+=F(isqrt(d2.numerator*10**24//d2.denominator),10**12)
    if full:
        raw=Counter();mass=Counter();amount=Counter()
        for w in product(*slots):
            p=F(1,d)
            for a,b in zip(w,w[1:]):p*=prob[a,b]
            c=sum(same(a,b) for i,a in enumerate(w) for b in w[:i])
            raw[c]+=p
            mass[w[0]]+=p;amount[w[0]]+=p*c
        assert sum(raw.values())==1 and sum(c*p for c,p in raw.items())==total
        print('nonzero histogram',sorted((c,str(t)) for c,t in raw.items() if t))
        print('first conditionals',sorted(set(amount[a]/mass[a] for a in mass)))
    return total

def actual_all():
    # Common denominator 4 for overlaps of the 24 rays. A path has 5 transitions.
    P=parse()
    S=[[a for a in P if a[2]==j] for j in range(6)]
    w={(a,b):F(4*dot(u,v)**2,dot(u,u)*dot(v,v)) for a,u in P.items() for b,v in P.items()}
    assert all(t.denominator==1 for t in w.values())
    w={k:int(t) for k,t in w.items()}
    H=Counter()
    for order in permutations(range(6)):
        c=0
        for i in range(5):
            for a in S[order[i]]:
                z={a:1}
                for j in range(i+1,6):
                    z={b:sum(t*w[x,b] for x,t in z.items()) for b in S[order[j]]}
                    c+=sum(t for b,t in z.items() if same(a,b))*4**(5-j+i)
        H[F(c,4**6)]+=1
    print('720 orders, min max, distinct:',min(H),max(H),len(H))
    assert min(H)>=1

if __name__=='__main__':
    print('base expectation',pair_formula(6,4,parse(),range(6),True))
    actual_all()
    A=(1,0);C=(0,1);B=(3,4);D=(4,-3)
    R={(0,0,0):A,(2,2,0):C,(0,0,2):C,(2,2,2):A,
       (1,1,1):B,(3,3,1):D,(1,1,3):D,(3,3,3):B}
    print('two-dimensional expectation',pair_formula(4,2,R,range(4),True))

