"""Round a numerical trajectory inside the rational affine solution space."""
from mix_moment import *
import math

def certify(A,den=10**8,tol=1e-6,save=None):
    Q=A.Q
    seed={i:round(y*den) for i,y in enumerate(A.y[:-1]) if y>tol}
    rhs={} if A.wrong else A.fixed
    rows=[dict(row) for row in Q.rows]
    for j,v in rhs.items():
        rows.append({j:1,-1:-v})
    if not A.wrong:seed[-1]=den
    print("using",len(seed),len(rows),flush=True)
    w=null(rows,set(seed),seed=seed)
    if A.wrong:
        g=math.gcd(*w.values())
        w={i:z//g for i,z in w.items()}
        scale=(w[A.roots[9]]//10)
    else:scale=w.pop(-1)
    assert scale>0
    print("scale digits",len(str(scale)),max(w.values()).bit_length(),flush=True)
    for s,j in A.roots.items():
        print(s,round(w.get(j,0)/scale,6),end=' ',flush=True)
        if w.get(j,0)==0:continue
        D,m=A.D,A.m
        V=np.array([w.get(i,0) for i in range(len(Q.var))]+[0],dtype=object)
        H=V[A.indices[s]]
        from verify_moment import psd
        H=[[H[i%D,j%D,(j//D-i//D)%m] for j in range(D*m)] for i in range(D*m)]
        print("rank",psd(H),flush=True)
    print()
    if save:
        with open(save,'w') as f:
            print('scale',scale,file=f)
            for (u,d),j in sorted(Q.var.items()):
                if w.get(j,0):print(','.join(map(str,u)) or '-',d,w[j],file=f)
    return w

if __name__=="__main__":
    m,r,wrong,lo,hi=map(int,sys.argv[1:6])
    margin=float(sys.argv[6])
    A=attempt(m,r,wrong,lo,hi,margin)
    if A:certify(A,save=sys.argv[7])
