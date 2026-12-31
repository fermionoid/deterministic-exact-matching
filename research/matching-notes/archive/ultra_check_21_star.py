from ultra_check_21_path import *
S=[(9,15),(6,8),(7,13),(2,10),(0,4),(5,9),(2,14),(3,5),(1,3)]
def expand(n,S,i,h,m):
    inc=lambda u: u+2*m*(u//2>i)
    return [(inc(x),inc(y)) for x,y in S]+[tuple(sorted((2*l+a,inc(2*h+a)))) for l in range(i+1,i+m+1) for a in range(2)]
def check(n,s,v=False):
    W=[n+1]*n+[1]*len(s)
    a=find(n,s,W)
    if a:
        return test(n,s,W,v)[0]
    return 0
if __name__=='__main__':
    for i in range(8):
        for h in range(8):
            k=check(10,expand(8,S,i,h,2))
            if k>=8:
                s=expand(8,S,i,h,5)
                z=check(13,s,True)
                print(i,h,k,z,flush=True)
