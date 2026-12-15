from ultra_check_04_red import *
from random import Random
from math import exp
def balance(w):
    t=sum(w[:10])
    return (t+sum(max(-x,0) for x in w), 10-t+sum(max(0,x-1) for x in w))
def optimize(weight):
    rng=Random(3041)
    adj=[[j for j,(a,b,v) in enumerate(E0) if a==i or b==i] for i in range(20)]
    def score(a,b):
        return max(a,b)+min(a,b)*.1
    best=10000
    for run in range(50):
        w=list(weight)
        a,b=balance(w)
        for iteration in range(6500):
            move=adj[rng.randrange(20)]
            d=1 if rng.randrange(2) else -1
            x=a+d
            y=b-d
            for j in move:
                x+=max(0,-w[j]-d)-max(0,-w[j])
                y+=max(0,w[j]+d-1)-max(0,w[j]-1)
            diff=score(x,y)-score(a,b)
            if diff<=0 or rng.random()<exp(-diff/(0.04+0.77*(1-iteration/6500))):
                a,b=x,y
                for j in move:w[j]+=d
                if score(a,b)<best:
                    best=score(a,b)
                    output=w[:]
        assert balance(w)==(a,b)
    return output
if __name__=='__main__':
    for weights in (W,[2*w-int(i in P) for i,w in enumerate(W)]):
        x=optimize(weights)
        print(x,balance(x))
