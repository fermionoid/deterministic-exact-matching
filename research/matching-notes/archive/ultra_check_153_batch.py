from ultra_check_153_three import *
import subprocess as sp
def get(T,r,s,k,n):
    return net(orders(n,T),r,s,k)
def run(B,n,c,cap=2000):
    lines=[];O=[]
    for b in B:
        adj,tag=get(*b,n)
        m=len(adj)
        lines.append(' '.join(map(str,[m]+[(tag>>j)&1 for j in range(m)]+[i for p in adj for i in p])))
    sol=sp.run(['./ultra_check_153_color',str(c),str(cap)],text=True,input='\n'.join(lines)+'\n',capture_output=True,check=True).stdout.splitlines()
    assert len(sol)==len(B)
    fail=[];caps=0
    for b,v in zip(B,sol):
        if v in ('no','cap'):
            caps+=v=='cap';fail.append(b)
        else:
            adj,tag=get(*b,n)
            m=len(adj)
            assert len(v)==m and all(x.isdigit() for x in v)
            for j in range(0,m,2):
                q={v[i] for i in adj[j]}
                assert len(q)==2 and q=={v[i] for i in adj[j+1]}
            for col in set(v):assert not sum(tag>>i&1 for i in range(m) if v[i]==col)%2
            O.append((b,n,v))
    print('n colors cap',n,c,cap,'passed',len(O),'failed',len(fail),'capped',caps,flush=True)
    return fail,O
def batch():
    B=list(typ(8));out=[]
    for c,n,cap in [(2,4,40),(3,4,5000),(3,6,5000),(3,8,5000),(3,10,5000),(4,4,5000),(4,6,5000),(4,8,5000),(5,8,5000)]:
        B,Q=run(B,n,c,cap);out+=Q
        if not B:break
    print('left',len(B))
    for b in B[:10]:print(b)
    return B,out
if __name__=='__main__':batch()
