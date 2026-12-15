from ultra_check_22_core import *
def lock(n,piv,options,scale=3,c=1):
    E=[(2*i,2*i+1,0,0) for i in range(n+1)]
    E.extend((2*i+1,(2*i+2)%(2*n),scale,int(i==n-1)) for i in range(n))
    for i,opt in zip(piv,options):
        z,w=2*n+(opt&1),2*n+1-(opt&1)
        x,y=2*i,2*i+1
        u,v=x-1,y+1
        t=opt>>1&1
        h=opt>>2&1
        E.extend([(z,x,0,t^1),(z,y,0,t),(u,w,0,t^h),(v,w,0,t^h^1),(v,u-1,c,h),(u,v+1,c,h)])
    return E

if __name__=='__main__':
 for n in range(4,12):
    for k in range(3,n-1):
        for opt in range(8):
            E=lock(n,[1,k],[0,opt])
            g=Graph(2*n+2,E)
            c=g.opts(g.U)
            if c[1]>>g.m==n*3:
                print('hit',n,k,opt,c)
                show(g)
            g.opts.cache_clear()
