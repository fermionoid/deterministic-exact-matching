from ultra_check_47_common import *
def gadget(x=(1,2,1,2,0),y=(1,2,1,2,0)):
    # 0,14,15; 10,16,17
    a=[0,14,15];b=[10,16,17]
    E=[(10,2),(2,3),(3,4),(4,0),(5,7),(6,8),(7,9),(8,5),(9,6),
       (0,5),(10,6),(2,7),(3,8),(4,9),(0,11),(0,12),(11,12),(10,1),(10,13),
       (1,13),(0,10),(11,1),(12,13)]
    for i,j in zip([3,9,14,15,20],x):E[i]=tuple(a[j] if t==0 else t for t in E[i])
    for i,j in zip([0,10,17,18,20],y):E[i]=tuple(b[j] if t==10 else t for t in E[i])
    E+=list(combinations(a,2))+list(combinations(b,2))
    return E,[mask(a+[11,12]),mask(b+[1,13]),mask(a),mask(b)]
def test(E,sets,verbose=True):
    C=[cut(E,S) for S in sets];m=len(E);n=1+max(map(max,E))
    P=pms(n,E)
    code=lambda p:tuple((p&T).bit_count()//2 for T in C)
    price=lambda t:sum(z*w for z,w in zip(t,(1,1,2,2)))
    F=[p for p in P if not any(code(p))]
    if verbose:print('P',len(P),Counter(map(code,P)),len(F))
    if not F or any(not any(p>>j&1 for p in F) for j in range(m)):return
    U=[p for p in P if price(code(p))<=2]
    if verbose:print('ranks',len(rank(F)),len(rank(U)),len(rank(P)))
    w=[]
    for S in range(1,1<<n,2):
        if S.bit_count()%2==0 or S.bit_count() in (1,n-1):continue
        D=cut(E,S)
        if all((D&p).bit_count()==1 for p in U):
            w.append(D)
    J=[p for p in P if all((D&p).bit_count()==1 for D in w if D)]
    if verbose:print('J',len(J),'rank',len(rank(J)),'tight',len(w))
    # Projected Petersen: edge 0..13 plus 20,21,22 as common XY.
    col=lambda p:(p&((1<<14)-1))|((int(bool(p&mask([20,21,22]))))<<14)
    faces={}
    for p in F:faces.setdefault(col(p),p)
    assert len(faces)==6
    for T in product(*( [p for p in F if col(p)==v] for v in faces )):
        a=[sum(p>>j&1 for p in T) for j in range(m)]
        if any(t%2 for t in a):continue
        B=[v//2 for v in a];u=mask(j for j,v in enumerate(B) if v%2)
        if len(rank(U+[u]))==len(rank(U)):continue
        if not lattice([row(p,m) for p in J],B):continue
        Q=functionals(m,J,[(p,0) for p in U]+[(u,1)])
        if Q:
            q=Q[0]
            print('FOUND',E,sets,B,T,'q',tuple(bits(q)), 'g',min(price(code(p)) for p in J if (p&q).bit_count()%2),flush=True)
            return True
if __name__=='__main__':test(*gadget())
