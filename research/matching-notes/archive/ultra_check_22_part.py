from ultra_check_22_fill import *
from itertools import combinations

def stuck(Q,T,k=3):
    n=len(Q)
    def good(i,j):return (T[i]>>((j-1-i)%n))&1
    def bad(i,j):return not (Q[i]>>((j-1-i)%n))&1
    for l in range(k,n+1):
        for c in combinations(range(n),l):
            if all(good(c[i],c[(i+1)%l]) and bad(c[i],c[(i+2)%l]) for i in range(l)):
                return c

def test(name):
    best=100
    cnt=Counter()
    for line in open('ultra_check_22_'+name+'.txt'):
        E=ast.literal_eval(line)
        G=Graph(1+max(max(u,v) for u,v,c,p in E),E)
        S=G.status()
        if not S:continue
        n,A,B,X,Y,Q,D=S
        T=trees(Q,D)[1]
        h=stuck(Q,T[0])
        direct=stuck(Q,D)
        opt=roots(G)
        cnt[bool(h),bool(direct),opt]+=1
        if h and opt[2] < best:
            best=opt[2]
            print(h,direct,opt)
            show(G)
            print(E)
        G.opts.cache_clear()
    print(name,cnt)
if __name__=='__main__':
 for p in sys.argv[1:]:test(p)
