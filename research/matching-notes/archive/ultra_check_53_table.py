"""An abstract six-terminal price table, without a claim of graph realizability."""
from itertools import combinations,product
raw={
'':(0,91),'CD':(24,102),'CE':(24,6),'DE':(-12,42),'CH':(72,30),'DH':(12,30),'EH':(12,102),'CDEH':(36,102),
'Cy':(12,-30),'Dy':(-48,42),'Ey':(-48,42),'CDEy':(-24,42),'Hy':(12,-6),'CDHy':(0,18),'CEHy':(0,18),'DEHy':(0,42),
'Cs':(-12,30),'Ds':(60,-30),'Es':(48,-30),'CDEs':(60,-6),'Hs':(12,30),'CDHs':(36,18),'CEHs':(36,18),'DEHs':(60,18),
'ys':(72,-6),'CDys':(72,-18),'CEys':(0,-18),'DEys':(0,-18),'CHys':(24,42),'DHys':(24,6),'EHys':(72,6),'CDEHys':(72,30)}
w={frozenset(k):v for k,v in raw.items()}
def partitions(U):
    if not U:
        yield []
        return
    a=min(U)
    for b in sorted(U-{a}):
        for R in partitions(U-{a,b}):yield [{a,b}]+R
def possible(A,B,i,j):
    for P in partitions(A^B):
        for shifts in product((0,1),repeat=len(P)):
            if sum(shifts)%2!=i^j:continue
            for sel in range(1<<len(P)):
                U=A;V=B;p=i;q=j
                for t,mask in enumerate(P):
                    if (sel>>t)&1:U=U^mask;V=V^mask;p^=shifts[t];q^=shifts[t]
                if w[U][p]+w[V][q]>w[A][i]+w[B][j]:break
            else:return True
    return False
def verify():
    assert len(w)==32 and all(not len(k)%2 and abs(u-v)<=91 for k,(u,v) in w.items())
    count=0
    for A,B in combinations(w,2):
        for i,j in product((0,1),repeat=2):
            assert possible(A,B,i,j),(A,B,i,j)
            count+=1
    print('exchange checks',count)
    cap={k:(min(x,y+90),min(y,x+90)) for k,(x,y) in w.items()}
    assert [k for k in w if w[k]!=cap[k]]==[frozenset()]
    w[frozenset()]=cap[frozenset()]
    for A,B in combinations(w,2):
        for i,j in product((0,1),repeat=2):assert possible(A,B,i,j)
    w[frozenset()]=raw['']
    # Enumerate all ordinary edges external to the abstract terminal table.
    # s is covered by As together with the table entry containing s.
    E=[('AB',0,0),('CD',0,0),('EH',0,0),('xy',0,0),('BC',30,1),('DE',30,1),('AH',30,1),
       ('Bx',26,1),('Ax',26,1),('As',3,0)]
    def outcomes(ex):
        for mask in range(1<<len(E)):
            a='';c=p=0
            for t,(e,z,q) in enumerate(E):
                if mask>>t&1:a+=e;c+=z;p^=q
            if len(set(a))<len(a) or set(a)&set(ex) or not set('ABx')<=set(a+ex):continue
            R=frozenset(set('CDEHy')-set(a+ex))|frozenset('s' if 's' in a else '')
            if R not in w:continue
            for i in range(2):yield mask,i,c+w[R][i],p^i
    true=list(outcomes(''))
    for m,i,c,p in true:
        if (m,i)==(15,0):assert (c,p)==(0,0)
        elif (m,i)==(120,0):assert (c,p)==(90,1)
        else:assert c>90*p
    assert (15,0,0,0) in true and (120,0,90,1) in true
    for ex,mask,c in [('AD',128,26),('CH',640,29),('EB',256,26)]:
        assert (mask,0,c,1) in list(outcomes(ex))
    print('outer full rows',len(true),'improvements 26,29,26 < 30')
    # An odd number of minimal products if minima per mask and target are unique.
    values=[]
    for P,Q in [('', 'CDEy'),('CD','Ey'),('CE','Dy'),('Cy','DE')]:
        for p in range(2):values.append(raw[P][p]+raw[Q][p])
    print('four-terminal product prices',values)
    assert values.count(min(values))==3
if __name__=='__main__':verify()

