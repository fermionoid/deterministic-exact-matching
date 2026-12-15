from ultra_check_04_small import g, E0, lines, positive, Y, ids
from random import Random
from math import exp

def dif(a,b):
    return tuple(sum((x>>i)&1 for x in a)-sum((x>>i)&1 for x in b) for i in range(30))

def constraints():
    weights=[w for i,j,w in E0]
    fee=lambda z:sum(weights[i] for i in ids(z))
    x=min(g.pm,key=fee)
    rows={dif([Y],[m]) for m in lines}
    rows.update(dif([m],[Y]) for m in positive)
    rows.update(dif([m],[x]) for m in g.pm if m!=x)
    for e,f,r,s in g.pairs:
        if e>=f or not ((x^Y)>>e&1) or not ((x^Y)>>f&1):
            continue
        pair=(1<<e)|(1<<f)
        poss=set(g.enum(s))
        cand=[a for a in g.enum(r) if (a|(x|Y))==x|Y and a^pair^x^Y in poss and (a|pair|(a^pair^x^Y))==x|Y]
        if not cand:
            continue
        rows.add(dif([x,Y],[pair,min(g.enum(r),key=fee),min(g.enum(s),key=fee)]))
    return sorted(rows)

def opt(bound, rows, attempts=40):
    rng=Random(404)
    rs=[[(j,pattern[i]) for j,pattern in enumerate(rows) if pattern[i]] for i in range(30)]
    for trial in range(attempts):
        w=[rng.randrange(bound+1) for _ in rs]
        margins=[sum(a*b for a,b in zip(row,w)) for row in rows]
        for it in range(6000):
            if min(margins)>0:
                return w
            i=rng.randrange(len(rs))
            step=rng.choice([-1,1])
            if not 0<=w[i]+step<=bound:continue
            diff=sum(max(0,1-margins[j]-step*b)-max(0,1-margins[j]) for j,b in rs[i])
            if diff<=0 or rng.random()<exp(-diff/(0.10+0.92*(1-it/6000))):
                w[i]+=step
                for j,b in rs[i]:margins[j]+=step*b
    return None
if __name__=='__main__':
    rows=constraints()
    print('conditions',len(rows))
    for d in range(2,15):
        ans=opt(d,rows,25)
        print(d,ans)
        if ans:
            print('expanded vertices',20+2*sum(max(0,x-1) for x in ans))
            g.run(ans,sum(ans[:10]),True)
            break
