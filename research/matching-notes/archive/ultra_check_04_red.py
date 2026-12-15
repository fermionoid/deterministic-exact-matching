from ultra_check_04_verify import Graph, E0, ids, parity, basis, reduce
W = [2,3,3,0,2,0,3,1,0,3,3,0,3,1,3,1,1,1,2,0,3,0,2,1,0,2,3,0,2,0]
P = [0,21,23,26]
def expand(w):
    red = []
    paths=[]
    nextid=20
    for (u,v,_),c in zip(E0,w):
        size = 2*max(0,c-1)
        path = [u]+list(range(nextid,nextid+size))+[v]
        nextid+=size
        paths.append(list(range(len(red),len(red)+len(path)-1)))
        red.extend((i,j,int(c>0 and k%2==0)) for k,(i,j) in enumerate(zip(path,path[1:])))
    return red,paths
if __name__=='__main__':
    E,L=expand(W)
    G=Graph(E)
    b=[c for _,_,c in E]
    s=[L[i][0] for i in P]
    print('red graph',G.n,len(E),s,'threshold',sum(W[:10]))
    for tie in [False,True]:
        X,missing,U,V,split,sep,stats=G.run(b,sum(W[:10]),tie)
        assert len(missing)==1
        p=sum(1<<i for i in s)
        assert all(not parity(p,v) for v in split.values())
        assert parity(p,X^missing[0])
