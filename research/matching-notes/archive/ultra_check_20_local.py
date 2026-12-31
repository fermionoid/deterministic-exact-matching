"""Independent finite checks of the substitution at every cost. Standard library only."""
from collections import defaultdict, Counter
from itertools import combinations,product
from pathlib import Path

if not __debug__:
    raise RuntimeError('Run with assertions')
K=512
RAD=1<<K
DIR=Path(__file__).resolve().parent


def subsets(n,s):
    for q in s:
        for T in combinations(range(n),q):
            yield sum(1<<i for i in T)


def bits(A):
    return bin(A).count('1')


def mon(t):
    return 1<<(t*K)


def digits(x):
    assert x>=0
    while x:
        yield x&(RAD-1)
        x>>=K


def D(x):
    return sum((i*v)<<(i*K) for i,v in enumerate(digits(x)))


def endpoints(W):
    return [(1<<u)|(1<<v) for u,v,c in W]


def configurations(n,E,free):
    # Independently choose the unmatched vertices, without using a deletion formula.
    adj=[[] for _ in range(n)]
    for j,(u,v,c) in enumerate(E):
        adj[u].append((j,1<<v,c))
        adj[v].append((j,1<<u,c))
    def dfs(A,U,t,chosen):
        if not A:
            yield U,t,chosen
            return
        v=A&-A
        if bits(U)<4:
            yield from dfs(A^v,U|v,t,chosen)
        for j,w,c in adj[v.bit_length()-1]:
            if w&A:
                yield from dfs(A^v^w,U,t+c,chosen|(1<<j))
    yield from dfs(free,0,0,0)


def true_table(n,E):
    R=defaultdict(int)
    for U,t,_ in configurations(n,E,(1<<n)-1):
        R[U]+=mon(t)
    return R


def file_table(m,extra):
    file='moment_extra.txt' if extra else 'moment_missing.txt'
    lines=(DIR/file).read_text().splitlines()
    scale=int(lines.pop(0).split()[1])
    out=defaultdict(int)
    for line in lines:
        word,t,z=line.split()
        U=[] if word=='-' else list(map(int,word.split(',')))
        group=set()
        for a in range(m):
            group.add(sum(1<<((v//m)*m+(a+v)%m) for v in U))
            group.add(sum(1<<((1-v//m)*m+(a-v)%m) for v in U))
        for M in group:
            out[M]+=int(z)*mon(int(t))
    # Only entries read by equations or moments matter for this algebra test.
    # Unreferenced four-sets have been set to zero. On the 40-vertex instance
    # check the homogeneous increment separately. No endpoint claim here.
    return out,scale


def equations(n,E,tab,den):
    # Sparse term bounds guarantee no digit carry on either side.
    q=n//2
    cap=max(1,len(E))**q*den
    assert max(1,sum(1+c for a,b,c in E))*cap<RAD
    A=endpoints(E)
    count=0
    for U in subsets(n,[0,2]):
        row=[0]*n
        cost=0
        for (i,j,c),f in zip(E,A):
            if f&U:
                continue
            x=tab.get(U|f,0)<<(K*c)
            row[i]+=x
            row[j]+=x
            cost+=c*x
        lhs=tab.get(U,0)
        assert D(lhs)==cost,(U,'cost')
        for i in range(n):
            if not U>>i&1:
                assert row[i]==lhs,(U,i)
                count+=1
        count+=1
    return count


def gram(E,tab):
    masks=endpoints(E)
    G=[[0]*len(E) for _ in E]
    for i,(u,v,c) in enumerate(E):
        G[i][i]=tab.get(masks[i],0)<<(K*c)
        for j in range(i):
            if not masks[i]&masks[j]:
                G[i][j]=G[j][i]=tab.get(masks[i]|masks[j],0)<<(K*(c+E[j][2]))
    return G


def gadget(a,H,l,r):
    # x=a (right), y=0 (left). Finals list the actual edges of the two states.
    P=defaultdict(list)
    full=[defaultdict(list),defaultdict(list)]
    for L,R in product((0,1),repeat=2):
        mask=(1<<(2*a))-1-(L<<a)-R
        for I,t,M in configurations(2*a,H,mask):
            val=t+l*L+r*R
            P[I].append((L,R,mon(val)))
            if I==0:
                assert L==R
                full[L][val].append(M|((L+2*R)<<len(H)))
    return P,full


def replace(n,E,tab,e,a,H,l,r,den=1,exact=False):
    u,v,w=E[e]
    P,full=gadget(a,H,l,r)
    assert full[0] and {d+w:len(M) for d,M in full[0].items()}=={d:len(M) for d,M in full[1].items()}
    base=sum(len(M)*mon(d) for d,M in full[0].items())
    A=1<<u
    B=1<<v
    ab=A|B
    old=(1<<n)-1
    oldids=[i for i in range(len(E)) if i!=e]
    newE=[E[i] for i in oldids]+[(n+x,n+y,c) for x,y,c in H]+[(u,n+a,l),(n,v,r)]
    newN=n+2*a
    C=len(newE)
    assert C**(newN//2)*den*max(2,sum(1+c for _,_,c in newE))<RAD
    missing={}
    for W in subsets(n,[0,2]):
        if W&ab:
            continue
        X=tab.get(W,0)
        Y=tab.get(W|ab,0)<<(K*w)
        assert X>=Y and D(X)-D(Y)==D(X-Y)
        # Check coefficientwise, so even a single borrow cannot be overlooked.
        for i,y in enumerate(digits(Y)):
            assert ((X>>(K*i))&(RAD-1))>=y
        missing[W]=X-Y
    new={}
    types=Counter()
    for U in subsets(newN,[0,2,4]):
        W=U&old
        I=U>>n
        if not I:
            z=base*tab.get(W,0)
        else:
            z=0
            for L,R,pol in P.get(I,[]):
                S=A*L+B*R
                if S&W:
                    continue
                if S or W&ab:
                    assert bits(W|S) in (0,2,4)
                    F=tab.get(W|S,0)
                else:
                    F=missing[W]
                z+=pol*F
                if F:
                    types[bits(W),bits(I),L,R]+=1
        if z:
            assert max(digits(z))<=den*C**((newN-bits(U))//2)
            new[U]=z
    if exact:
        assert new==true_table(newN,newE)
    count=equations(newN,newE,new,den)
    # Compare every entry after coupling complete states one configuration at a time.
    # A fresh edge maps to a constant plus a multiple of the old indicator b_e.
    G=gram(E,tab)
    expected=[[0]*len(newE) for _ in newE]
    for d,lst in full[0].items():
        for M,N in zip(lst,reversed(full[1][w+d])):
            forms=[(0,i,1) for i in oldids]
            for i in range(len(H)+2):
                x=(M>>i)&1
                y=(N>>i)&1
                forms.append((x,e,y-x))
            for i,(x,f,y) in enumerate(forms):
                for j,(a0,g,b0) in enumerate(forms):
                    val=x*a0*tab.get(0,0)+x*b0*G[g][g]+y*a0*G[f][f]+y*b0*G[f][g]
                    expected[i][j]+=val*mon(d)
    assert expected==gram(newE,new)
    return count,types


def main():
    # Exhaustive small two-by-two gadgets including absent, blue, red.
    E=[(i,3+j,(i+2*j)%3) for i,j in product(range(3),repeat=2)]
    tab=true_table(6,E)
    num=0
    for rows in product((-1,0,1),repeat=4):
        H=[(j//2,2+j%2,c) for j,c in enumerate(rows) if c!=-1]
        for l,r in product((0,1),repeat=2):
            _,full=gadget(2,H,l,r)
            for e in (0,1,2):
                w=E[e][2]
                if full[0] and {d+w:len(M) for d,M in full[0].items()}=={d:len(M) for d,M in full[1].items()}:
                    replace(6,E,tab,e,2,H,l,r,exact=True)
                    num+=1
    print('small exact substitutions',num,flush=True)
    # Balanced 4+4 gadget: first row and row 1 have identical three choices;
    # x is a leaf attached only to row 1. P=4+2X^2, both cost classes tied.
    H=[(0,j+4,2*int(j==3)) for j in (1,2,3)]
    H.extend((i,4+j,2*int(i==1 and j==3)) for i in (1,2,3) for j in (1,2,3))
    H.append((1,4,0))
    for m,s in [(16,5),(20,9)]:
        E=[(i,m+(i+d)%m,d%2) for i in range(m) for d in [0,1,2,s]]
        tab,den=file_table(m,m==20)
        equations(2*m,E,tab,den)
        for e in (0,1):
            a,b=replace(2*m,E,tab,e,4,H,e,0,den)
            print('old m, cost, equations, mixed states',m,e,a,dict(b),flush=True)


if __name__=='__main__':
    main()
