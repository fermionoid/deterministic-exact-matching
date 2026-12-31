"""Closed certificates for the short support and full algebraic rank."""
from functools import lru_cache

B1 = [19,61,12,11,1,5,44,0,10,3,36,38,50,56,79,49,25,47,27,54,26,64,71,82,77,58,72,80,74,76,78,53,73,70,51,81,16,63,23,45,59,84,48,40,57,8,39,4,34,13,30,32,28,66,69,67,65,24,31,15,17,14,7,46,9,2,6,18,68,33,52,35,55,60,75,62,37,41,43,22,42,20,29,21,83]

B2 = [344,414,153,107,105,445,114,437,343,439,83,472,383,353,471,456,385,95,452,327,285,484,277,16,379,115,201,324,199,485,138,375,87,94,242,226,366,476,308,220,133,267,241,318,86,25,474,152,313,125,167,182,165,299,35,271,62,462,28,295,80,341,82,191,251,9,2,6,26,259,350,214,127,355,157,279,98,231,272,179,81,255,297,329,432,194,330,320,198,237,347,44,203,361,323,261,217,436,175,234,296,469,317,134,45,440,395,113,93,96,262,31,405,4,264,202,352,216,218,197,219,254,249,303,171,184,373,32,58,406,412,164,166,307,304,177,393,342,74,236,463,256,441,447,346,129,390,466,170,433,66,53,183,282,159,210,77,99,380,200,76,448,160,91,394,374,442,372,402,384,46,78,40,156,276,204,398,222,181,193,428,232,392,163,470,38,292,407,151,421,119,316,79,481,335,281,247,283,365,455,467,338,345,260,33,269,403,106,169,416,63,59,61,238,312,102,363,399,265,389,266,124,180,141,319,60,321,225,174,240,148,351,147,357,334,291,311,227,143,314,284,288,257,409,322,88,397,387,154,56,67,268,192,418,424,36,275,248,453,209,306,71,487,7,14,30,8,246,123,430,117,458,360,111,309,364,356,378,103,444,110,478,396,116,434,263,139,250,137,381,461,73,301,435,172,376,400,206,286,425,104,370,109,178,144,278,480,348,475,451,70,47,50,315,215,212,245,41,252,332,274,486,149,298,386,358,289,85,92,427,84,168,24,12,449,423,273,459,208,51,189,132,359,211,473,244,142,482,310,145,228,349,280,126,140,454,68,420,417,34,57,426,118,464,331,121,243,477,18,27,122,362,120,457,101,300,190,0,10,3,336,100,468,354,239,22,287,187,49,369,229,450,294,339,112,72,443,401,465,340,161,235,233,413,302,188,325,488,446,326,377,328,290,186,410,221,13,54,422,55,388,150,39,64,135,155,42,97,29,207,479,337,258,270,69,130,52,419,37,131,367,176,408,65,48,90,43,136,128,333,75,411,382,223,230,185,89,438,483,224,146,293,205,162,305,15,17,195,253,431,19,108,196,23,21,460,415,404,173,391,213,429,158,371,368,20,11,1,5]


def neighbors(C):
    n=len(C)
    adj=[None]*n
    for i,x in enumerate(C):
        adj[x]=(C[(i+1)%n],C[i-1])
    return adj


def short_support(B,limit):
    N=len(B)
    assert N%2==1 and sorted(B)==list(range(N))
    adj=neighbors(list(range(N))),neighbors(B)
    cycles=[]
    def explore(path):
        n=len(path)
        for v in adj[(n-1)%2][path[-1]]:
            if v==path[0] and n%2==0:
                cycles.append(sum(1<<i for i in path))
            elif n<2*limit and v>path[0] and v not in path:
                explore(path+(v,))
    for v in range(N):
        explore((v,))
    assert len(cycles)==len(set(cycles))
    @lru_cache(None)
    def pf(M,col):
        if M==0:return 1
        v=(M&-M).bit_length()-1
        result=0
        for sign,w in zip((1,-1),adj[col][v]):
            if M>>w&1:
                odd=(M&((1<<w)-1)).bit_count()%2
                result+=sign*(1 if odd else -1)*pf(M^(1<<v)^(1<<w),col)
        return result
    terms={0}
    for cyc in cycles:
        extra={z|cyc for z in terms if not z&cyc and (z|cyc).bit_count()<=2*limit}
        assert terms.isdisjoint(extra)
        terms.update(extra)
    def labels(z):
        return tuple(i for i in range(N) if z>>i&1)
    print("cycles",sorted(map(labels,cycles)))
    rows=[]
    for d in range(1,limit+1):
        row={labels(z):pf(z,0)*pf(z,1) for z in terms if z.bit_count()==2*d}
        print(d,sorted(row.items()))
        rows.append(row)
    return rows


def determinant(A,p):
    H=[row[:] for row in A]
    z=1
    for i in range(len(H)):
        j=next((j for j in range(i,len(H)) if H[j][i]%p),None)
        if j is None:return 0
        if i!=j:
            H[i],H[j]=H[j],H[i]
            z=-z
        z=z*H[i][i]%p
        inv=pow(H[i][i],-1,p)
        for k in range(i+1,len(H)):
            f=H[k][i]*inv%p
            H[k]=[(a-f*b)%p for a,b in zip(H[k],H[i])]
    return z


def diagonal_minor(B,p,first,columns):
    # Only propagate the required initial basis vectors as columns.
    n=len(B)
    X=list(range(1,n+1))
    A=neighbors(list(range(n)))
    C=neighbors(B)
    def step(P,G):
        return [[(X[i]*a-X[j]*b)%p for a,b in zip(P[i],P[j])] for i,j in G]
    P=[[int(i==j) for j in columns] for i in range(n)]
    M=[]
    for k in range(1,n//2+1):
        P=step(step(P,C),A)
        if k>=first:
            M.append([P[i][j] for j,i in enumerate(columns)])
    assert len(M)==len(columns)
    return determinant(M,p)


def charpoly(H,p):
    # Hessenberg similarity, then leading principal polynomial recurrence.
    n=len(H)
    for j in range(n-2):
        t=next((i for i in range(j+1,n) if H[i][j]),None)
        if t is None:continue
        if t!=j+1:
            H[t],H[j+1]=H[j+1],H[t]
            for row in H:
                row[t],row[j+1]=row[j+1],row[t]
        inv=pow(H[j+1][j],-1,p)
        for i in range(j+2,n):
            if not H[i][j]:continue
            f=H[i][j]*inv%p
            H[i]=[(a-f*b)%p for a,b in zip(H[i],H[j+1])]
            for row in H:
                row[j+1]=(row[j+1]+f*row[i])%p
    Q=[[1]]
    for j in range(n):
        row=Q[-1]+[0]
        prod=1
        for i in range(j,-1,-1):
            c=prod*H[i][j]%p
            for h,u in enumerate(Q[i]):
                row[j+1-i+h]=(row[j+1-i+h]-c*u)%p
            if i:prod=prod*H[i][i-1]%p
        Q.append(row)
    return Q[-1]


def recover(B,p,zero=None):
    n=len(B)
    X=[0 if i==zero else i+1 for i in range(n)]
    R=neighbors(B)
    # Build each actual coefficient of AXBX without using diagonal powers.
    H=[[0]*n for i in range(n)]
    for i in range(n):
        for j,s in (((i+1)%n,1),((i-1)%n,-1)):
            for z,k in zip((1,-1),R[j]):
                H[i][k]=(H[i][k]+s*z*X[j]*X[k])%p
    raw=charpoly(H,p)
    sol=[1]
    for j in range(1,n//2+1):
        sol.append((raw[j]-sum(sol[i]*sol[j-i] for i in range(1,j)))*pow(2,-1,p)%p)
    assert all(sum(sol[i]*sol[t-i] for i in range(len(sol)) if 0<=t-i<len(sol))%p==s
               for t,s in enumerate(raw))
    return sol


def independent(B,p):
    full=recover(B,p)
    rows=[]
    for j in range(42):
        dropped=recover(B,p,j)
        rows.append([(u-v)%p for u,v in zip(full[1:],dropped[1:])])
    return determinant(rows,p)


if __name__=="__main__":
    def check_short(B,U,V,t):
        a=(1,2,5,6)
        b=(2,3,9,10)
        c=(0,1,10,11)
        def union(x,y):
            assert set(x).isdisjoint(y)
            return tuple(sorted(x+y))
        if t==5:
            expected=[{U:-1},{a:-1,b:-1,c:1},
                      {V:-1,union(a,U):1,union(b,U):1},{union(U,V):1},
                      {union(b,V):1,union(c,V):-1}]
        else:
            expected=[{},{a:-1,b:-1,c:1},{U:1},{V:-1},
                      {union(a,U):-1,union(b,U):-1},
                      {union(b,V):1,union(c,V):-1}]
        assert short_support(B,t)==expected
    check_short(B1,(11,12),(6,7,14,15,17,18),5)
    first=diagonal_minor(B1,101,1,list(range(42)))
    direct=independent(B1,101)
    print("D=85 diagonal powers",first,"direct Jacobian",direct)
    assert first==direct==19
    check_short(B2,(11,12,20,21,23,24),(6,7,14,15,17,18,26,27),6)
    second=diagonal_minor(B2,1009,2,list(range(243)))
    print("D=489 diagonal powers",second,"Jacobian",(-second)%1009)
    assert second==882

