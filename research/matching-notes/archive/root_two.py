from itertools import combinations,product
from collections import Counter
from check_switch import tree,adjacent,exceptions
M=[(0,7),(1,5),(2,4),(3,13),(6,10),(8,12),(9,11)]
N=[(0,7),(1,11),(2,6),(3,5),(4,8),(9,13),(10,12)]
def ok(L):
    A=sorted(t for edge in L for t in edge)
    return all((s^t)&1 for s,t in zip(A,A[1:]+A[:1]))
def sw(M,x,y):
    a,b=M[x];c,d=M[y]
    rest=[e for i,e in enumerate(M) if i not in (x,y)]
    for T in [[(a,c),(b,d)],[(a,d),(b,c)]]:
        P=list(map(lambda f:tuple(sorted(f)),T))
        if tree(rest+P):return T
def generate(W):
    (x,y)=sorted(j for e,j in exceptions(W,adjacent(W)))
    h,l=[next(iter(adjacent(W)[i])) for i in (x,y)]
    t=next(iter(adjacent(W)[h]-{0,x}))
    g=next(iter(adjacent(W)[l]-{0,y}))
    D=dict(H=W[h],G=W[t],F=W[x],K=W[l],T=W[g],L=W[y],A=W[0],B=W[0])
    D['a'],D['f']=sw(W,0,x)
    D['b'],D['l']=sw(W,0,y)
    return D
def terms(D):
    labels={}
    def sub(seq,s,edges):
        if not seq:
            if s and ok(edges):
                labels[''.join(sorted(s))]=0
            return
        k=seq[0];sub(seq[1:],s,edges)
        a,b=D[k]
        if any(a in e or b in e for e in edges):return
        if any(k in p and any(x in s for x in p) for p in ('AFaf','BLbl')):return
        sub(seq[1:],s+k,edges+[D[k]])
    sub(list(D.keys()),'',[]);return labels
def decompose(X,ts):
    def rec(cnt,lo):
        if not cnt:yield [];return
        k=min(cnt)
        for t in ts:
            if t>=lo and k==t[0] and all(cnt[c] for c in t):
                for rem in rec(cnt-Counter(t),t):yield [t]+rem
    yield from rec(Counter(X),'')
def test(W,verbose=True):
    D=generate(W)
    ts=terms(D)
    if verbose:print(D,ts.keys())
    eq=dict()
    for P in ['AF','af']:
        for Q in ['BL','bl']:
            X=P+Q+'HKGT'*2+'FL'
            ds=list(decompose(X,ts))
            if verbose:print(X,len(ds))
            for d in ds:
                for s in d:eq.setdefault(s,d)
    # target p: p(F)=p(H)=a, G=1+a, L=K=b,T=1+b, A=B=1+a+b
    # p(A+F)=1+b implies a,f hit KTL (which is 1+b) once
    for s,d in eq.items():
        vals=[]
        for a,b in product((0,1),repeat=2):
            p=dict(F=a,H=a,G=1^a,L=b,K=b,T=1^b,A=1^a^b,B=1^a^b)
            for w,z,v,q in [('a','f','G','A'),('b','l','T','B')]:
                if ok([D[v],D[w]]):p[w]=p[v];p[z]=p[v]^p[q]^p['F' if w=='a' else 'L']
                else:p[z]=p[v];p[w]=p[v]^p[q]^p['F' if w=='a' else 'L']
            vals.append(sum(p[c] for c in s)%2)
        if any(vals):print(s,vals,d)
if __name__=='__main__':
    test(M);test(N)
