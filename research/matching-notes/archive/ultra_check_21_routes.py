from ultra_check_21_chain import *
def routes(m):
    n=2*m+2
    S=chain(m)
    adj=[[] for _ in range(2*n)]
    for u,v in S:
        adj[u].append((v^1,0))
        adj[v].append((u^1,0))
    for i in range(n):
        adj[2*i+1].append(((2*i+3)%(2*n),1))
        adj[(2*i+2)%(2*n)].append((2*i,1))
    for i in range(n):
        stk=[(2*i+1,1<<i,0,[])]
        d={}
        while stk:
            u,mask,k,r=stk.pop()
            r=r+[('+' if u%2 else '-')+str(u//2)]
            key=(k,len(r),r)
            if u%2==1 and (u//2 not in d or key<d[u//2]):d[u//2]=key
            for v,c in adj[u]:
                if mask>>(v//2)&1:continue
                stk.append((v,mask|1<<(v//2),k+c,r))
        yield d
if __name__=='__main__':
 m=6
 n=2*m+2
 for i,d in enumerate(routes(m)):
    print('i',i,' '.join(str(d[j][0]) for j in range(n)))
    if i in [0,1,2,3,4,5,6,7,8,n-4,n-3,n-2,n-1]:
        for j in [(i+t)%n for t in [2,3,4,5,6,7]]:
            print(j,''.join(d[j][2]),end='  ')
        print()
