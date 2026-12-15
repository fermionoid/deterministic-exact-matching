from six_routes import *
def check(T):
    a,b,c,d,e,f=T # a0,b0,a1,b1,a2,b2
    if a!=b or (d!=e and tuple(sorted((d,e))) not in [tuple(sorted(q)) for q in E[5:]]):return
    X=[p%5 for p,q in [(c,d),(e,f)] if p!=q]
    if len(set(X))<len(X):return
    F=set(range(5))-set(X)
    P={j:-1 for j in range(5,15)}
    for v in range(10):
        if v%5 in X:
            # one virtual interval
            cyc=[a,c,e,d,f,b]
            if sum((v==u)!=(v==w) for u,w in zip(cyc,cyc[1:]+cyc[:1]))!=2:return
    if d!=e:
        j=next(j for j in P if {d,e}==set(E[j]))
        P[j]=1
    J=[[j for j in P if v in E[j]] for v in range(10)]
    def rec(todo):
        if not todo:
            M=[{j for j in P if P[j]==s} for s in [0,2]]
            C=union(M[0]|M[1])
            if C[a]!=C[b] or C[d]!=C[e]:return
            if not ok(M[0]|F,[(c,e),(b,f)]) or not ok(M[1]|F,[(a,c),(d,f)]):return
            yield tuple(P[j] for j in P)
            return
        v=max(todo,key=lambda v:sum(P[j]!=-1 for j in J[v]))
        w=[j for j in J[v] if P[j]==-1]
        for z in product([0,2],repeat=len(w)):
            for j,k in zip(w,z):P[j]=k
            if (sum(P[j]==0 for j in J[v])+(a==v)+(d==v))%2 and (sum(P[j]==2 for j in J[v])+(b==v)+(e==v))%2:yield from rec(todo-{v})
            for j in w:P[j]=-1
    yield from rec(set(range(10)))
def all():
    for d,e in product(range(10),repeat=2):
        for c in (d,(d+5)%10):
            for f in (e,(e+5)%10):
                T=(0,0,c,d,e,f)
                for p in check(T):yield T,p
if __name__=='__main__':
 C=Counter()
 for t,p in all():
    _,_,c,d,e,f=t
    k=(c!=d,e!=f,d==e,c==0,f==0)
    C[k]+=1
    if C[k]<2:print(k,t,p)
 print(C)
