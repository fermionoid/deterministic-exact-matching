from ultra_check_23_cases import *


def subdiv(k,l,parallel=False):
    # The two chord endpoints have positions A_0 and B_0 with q_0=2.
    E=[(0,1,0,0),(2,3,0,0),(4,5,0,0),(1,2,3,0),(3,4,3,0),(5,0,3,1)]
    H=6
    for a,b,t in [(2,4,k),(1,5,l)]:
        vertices=[a]+list(range(H,H+2*t))+[b]
        H+=2*t
        for i,(x,y) in enumerate(zip(vertices,vertices[1:])):
            E.append((x,y,int(i==0),0))
    if parallel:E.append((0,1,0,0))
    return Check(H,E)


if __name__=='__main__':
    for k,l in [(0,0),(1,0),(1,1),(3,2),(4,5),(10,15),(50,53)]:
        G=subdiv(k,l)
        a=G.interval_audit()
        assert len(G.all[0])==2 and a[0]==3 and len(a[1])==1 and a[1][0][4]==k+l+2
        print('subdivisions',k,l,G.n,'PMs',len(G.all[0]),'intervals',a,flush=True)
        if k+l<=5:G.implementation()
        elif k+l<=10:G.implementation(nx=False)
