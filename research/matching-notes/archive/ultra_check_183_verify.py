"""Exact exhaustive certificate. Zero-based rows and columns. No external dependencies."""
from itertools import permutations,combinations,product
from collections import defaultdict,Counter

def orders(E):
    n=len(E['D'])
    for a,b,c in permutations("DFG"):
        A=E[a];B=E[b];C=E[c]
        rows=[0]
        while len(rows)<n:
            rows.append(A.index(B[rows[-1]]))
        if len(set(rows))<n:return
        cols=[A[i] for i in rows]
        assert all(B[x]==cols[(t+1)%n] for t,x in enumerate(rows))
        p=[cols.index(C[x]) for x in rows]
        diff=[(v-u)%n for u,v in enumerate(p)]
        yield a+b+c,rows,cols,p,diff

def txt(X):
    return ''.join(map(str,X))

def sign(P):
    return (-1)**sum(x>y for i,x in enumerate(P) for y in P[i+1:])

def digits(E,word):
    return [E[c][i] for i,c in enumerate(word)]

def winding(ABC,rows,delta,word):
    a,b,c=ABC
    used=[delta[i] for i,x in enumerate(rows) if word[x]==c]
    w,rem=divmod(len([x for x in word if x==b])+sum(used),len(rows))
    assert rem==0
    return w,used

def graph(p):
    n=len(p)
    return {'D':list(range(n)), 'F':list(range(1,n))+[0], 'G':list(p)}

def witness():
    E=graph([2,4,1,5,7,8,0,3,6])
    views=list(orders(E))
    assert len(views)==6
    by_F=defaultdict(list)
    sols=[]
    for J in combinations(range(9),3):
        complement=set(range(9))-set(J)
        count=0
        for k in range(7):
            for A in combinations(sorted(complement),k):
                word=''.join('G' if i in J else 'F' if i in A else 'D' for i in range(9))
                img=digits(E,word)
                if len(set(img))==9:
                    count+=1
                    by_F[k].append(txt(J))
                    if k==3:sols.append(word)
        assert count<=1
    print('G triples by F count:',sorted(by_F.items()))
    assert sols==['DFGGDFFGD','DDDFFGFGG']
    for w in sols:print(w,txt(digits(E,w)),sign(digits(E,w)))
    for a,r,c,p,d in views:
        shifts=[winding(a,r,d,w) for w in sols]
        print(a,txt(r),txt(c),txt(p),txt(d),shifts)
        assert all(w==2 for w,h in shifts)
        assert sum(sign([c.index(digits(E,x)[v]) for v in r]) for x in sols)==0
    assert sum(sign(digits(E,x)) for x in sols)==0

def minimal():
    for n in (3,5,7):
        total=0;positive=0
        for p in permutations(range(n)):
            E=graph(p)
            views=list(orders(E))
            if len(views)!=6:continue
            total+=1
            tab=defaultdict(Counter)
            for word in product('DFG',repeat=n):
                if len(set(word))!=3:continue
                image=digits(E,word)
                if len(set(image))!=n:continue
                key=tuple(word.count(t) for t in 'DFG')
                W=tuple(winding(a,r,d,word)[0] for a,r,c,u,d in views)
                tab[key][W]+=sign(image)
            positive+=len(tab)
            for key,s in tab.items():
                assert any(s.values()),(n,p,key,s)
        print('smaller K:',n,'graphs',total,'nonempty positive layers',positive)
if __name__=='__main__':
    witness()
    minimal()

