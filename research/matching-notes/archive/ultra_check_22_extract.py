from ultra_check_22_part import *

def info(E):
 N=max(max(u,v) for u,v,w,p in E)+1
 g=Graph(N,E)
 s=g.status()
 if s is None:return
 n,A,B,X,Y,Q,D=s; _,T=trees(Q,D)
 g.opts.cache_clear()
 R=tuple(tuple(i for i in range(n) if row[i]>>(n-1)) for row in T)
 gap=[(i,j+1) for i in range(n) for j in bits(T[2][i]&~T[1][i])]
 dgap=[(i,j+1) for i in range(n) for j in bits(D[i]&~T[0][i])]
 return n,R,gap,dgap,stuck(Q,D),sum(x>>(n-1) for x in D)

def scan(t):
 for line in open('ultra_check_22_'+t+'.txt'):
    if not line.startswith('['):continue
    E=ast.literal_eval(line)
    s=info(E)
    if s:yield E,s

if __name__=='__main__':
 for t in sys.argv[1:]:
    L=list(scan(t))
    for crit in (lambda s:len(s[2]),lambda s:int(s[4]!=None and s[-1]==0)):
        E,s=max(L,key=lambda p:(crit(p[1]),-len(p[1][1][0]),-len(p[0])))
        print(t,s,E)
