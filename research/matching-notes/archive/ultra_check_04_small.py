from ultra_check_04_verify import E0, Graph, ids, parity
from itertools import product
def pc(x):
    return bin(x).count('1')
g=Graph(E0)
Y=1023
P=sum(1<<i for i in (0,21,23,26))
lines=[next(m for m in g.pm if m & ~Y == (15<<i)) for i in range(10,30,4)]
positive=[m for m in g.pm if m!=Y and parity(P,m)]
cnt=0
def candidates():
    for y in range(1024):
        pools=[[s<<(4*i+10) for s in range(16) if pc(s)<pc(y&~m)] for i,m in enumerate(lines)]
        if not all(pools):continue
        lowest=[pc(y&~z)+1 for z in positive]
        filtered=[m&~Y for m in positive]
        mx=[sum(max(pc(bundle&mask) for bundle in row) for row in pools) for mask in filtered]
        if any(a>b for a,b in zip(lowest,mx)):continue
        for word in product(*pools):
            s=sum(word)
            if all(pc(s&mask)>=bound for mask,bound in zip(filtered,lowest)):
                yield s|y
if __name__=='__main__':
    for mask in candidates():
        cnt+=1
        costs=[mask>>i&1 for i in range(len(E0))]
        X,miss,A,B,AA,p,stat=g.run(costs,pc(Y&mask),True,False)
        if miss:
            print('FOUND binary',list(ids(mask)))
            g.run(costs,pc(Y&mask),True,True)
            break
    print('tested',cnt)
