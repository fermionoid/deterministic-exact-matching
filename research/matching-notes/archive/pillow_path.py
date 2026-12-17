from pillow import *
def layer(n,k):
    if k<0 or k>n or (k&1):return
    if k==0:
        yield frozenset();return
    for x in range(k-1,n):
        for a in layer(x-1,k-2):
            yield a|{x,x+1}
def matched(A,X):
    b=0
    for i in A:
        if i not in X:
            if b:return False
        else:b^=1
    return True
def chain(A,B):
    A=list(A);B=list(B)
    while len(A)>=2:
        xs=pairs(A,B)
        if not xs:break
        for a in xs[0]:
            A.remove(a);B.remove(a)
    return len(A)//2
def assess(n,s):
    B=folded(n,s);m=len(B);A=range(1,m+1);g=oddgap(n,s)
    rest=[]
    for F in layer(m-1,g-1):
        X=F|{m}
        if matched(B,X):
            rest.append((chain([i for i in A if i not in X],[i for i in B if i not in X]),X))
    return rest
if __name__=="__main__":
    for n in range(7,67,2):
        bad=[]
        for s in range(1,n//2+1):
            if gcd(n,s)>1 or min(pow(s,-1,n),n-pow(s,-1,n))<s:continue
            a=assess(n,s)
            if min(a)[0]>0:bad.append((s,oddgap(n,s),min(a)[0],len(a)))
        print(n,bad[:5],flush=True)
