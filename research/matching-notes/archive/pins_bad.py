from pins_face import *
def trials(H,mode=0,limit=16):
    if not H.pm:return
    D=markings(H)
    B={}
    for e,x in enumerate(D):
        y=1<<e
        while x and x.bit_length() in B:
            z,u=B[x.bit_length()]
            x^=z;y^=u
        if x:B[x.bit_length()]=(x,y)
    if len(B)>limit or len(B)<2:return
    vals=list(B.values())
    F=(1<<len(H.pm))-1
    cov={}
    for e,f in combinations(range(len(D)),2):
        z=D[e]&D[f]
        if z:cov[z]=e,f
    if not cov:return
    S,P=0,0
    for i in range(1,1<<len(B)):
        a,b=vals[(i&-i).bit_length()-1]
        S^=a;P^=b
        if S==F:continue
        bad=0
        for Z in D:
            if not S&Z:bad|=Z
        if not bad:continue
        good=0
        for Z in cov:
            if not Z&bad:good|=Z
            if mode==1 and good&S or not S&~good:break
        if mode==0 and S&~good or mode==1 and not good&S:
            yield S,P,[j for j,Z in enumerate(D) if Z and not S&Z],S&~good
if __name__=='__main__':
    import sys
    rng=Random(6213)
    for n in (8,10,12,14,16,18,20):
        for which in (0,1,3):
            for j in range(300):
                G=randomg(n,n+1,rng,which)
                t=next(trials(G,int(sys.argv[1])),None)
                if t:
                    print(n,which,G.E,len(G.pm),t,flush=True)
                    break
            else:print('pass',n,which,flush=True)
