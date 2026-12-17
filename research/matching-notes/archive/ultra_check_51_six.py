"""Exhaustive strict six-cycle test through three exterior matched pairs."""
from ultra_check_51_price import graph,price,test,generate,add
from collections import Counter
def main(k):
    V=list(generate(1,k));W=list(generate(2,k))
    c=Counter()
    for R in generate(0,k,True):
        for same in (True,False):
            u=[x for x in V if test(0,1,R,x,same)]
            w=[x for x in W if test(0,2,R,x,True)]
            for S in u:
                for T in w:
                    if not test(1,2,S,T,same):continue
                    c['same' if same else 'different']+=1
                    assert price(*graph([R,S,T],same)) is None
        if len(R[3])>=k:continue
        # Q0 contains an odd independent exterior cycle. Both orientations forced.
        u=[x for x in V if all(test(0,1,R,x,y) for y in [True,False])]
        w=[x for x in W if all(test(0,2,R,x,y) for y in [True,False])]
        for S in u:
            for T in w:
                if not test(1,2,S,T,False):continue
                c['odd exterior']+=1
                # Remaining set in all survivors here is a single exterior pair.
                assert k==3 and len(R[3])==2
                n,q,E,X,Y,J,_=graph([R,S,T],False)
                P,M=J[0]
                J[0]=(P,M^(1<<5)^(1<<len(E)))
                E.append((10,11))
                B={}
                for j in range(q+3):assert add(B,2<<j|int(j>=q))
                for P,M in J:assert add(B,(M^P)<<1)
                assert price(n,q,E,X,Y,J,B) is None
    print('k',k,'all excluded',dict(c))
if __name__=='__main__':
    for k in range(4):main(k)
