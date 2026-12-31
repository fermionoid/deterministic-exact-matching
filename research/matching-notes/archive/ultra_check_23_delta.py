from ultra_check_23_compare import trial
from ultra_check_23_cases import *

edges=[(0, 1, 1, 0), (0, 4, -3, 1), (0, 6, -1, 0), (0, 7, 3, 0), (0, 9, 1, 0), (1, 2, 2, 1), (1, 3, 2, 1), (1, 4, 1, 1), (1, 5, 2, 1), (2, 3, 3, 0), (2, 6, -2, 0), (2, 7, 1, 1), (2, 8, 0, 1), (2, 9, 1, 0), (3, 7, 1, 1), (3, 8, 1, 1), (3, 9, -2, 1), (4, 5, -1, 0), (4, 6, 3, 0), (5, 6, -2, 0), (6, 7, 1, 1), (7, 8, 2, 0), (7, 9, -1, 0), (8, 9, -1, 1)]


def shrink(E):
    for i in range(len(E)-1,-1,-1):
        e=E[:i]+E[i+1:]
        g=Check(10,e)
        if g.y is not None and trial(g):E=e
    for i,(a,b,w,p) in enumerate(E):
        for d in range(abs(w)):
            e=E[:i]+[(a,b,d*(-1 if w<0 else 1),p)]+E[i+1:]
            g=Check(10,e)
            if g.y is not None and trial(g):E=e;break
    return E


def saved_rounds(G):
    hist={}
    def capture(frame,event,arg):
        if frame.f_code is not Merge.solve.__code__:return
        if event=='line' and frame.f_lineno==98:
            loc=frame.f_locals
            hist[loc['t']]={k:z for k,(w,z) in loc['begin'].items()}
        return capture
    sys.settrace(capture)
    try:actual=Merge(G.n,G.E).solve()
    finally:sys.settrace(None)
    assert actual==G.truth
    return hist


if __name__=='__main__':
    E=shrink(edges)
    H=Check(10,E)
    t,k,z,r,s,c,other=trial(H)
    print('E',E,'truth',H.truth,'interval',H.interval_audit())
    print(t,members(k[0]),k[1],other)
    for m in [z,r,s,c]:
        print('edges',members(m),'cost',H.key(m)[0],'label',H.label(m),'missing',members(H.full^H.support(m)))
    hist=saved_rounds(H)
    for q,A in hist.items():print('t',q,'len',len(A),'key',A.get(k),'P and Q present',r in A.values(),s in A.values())
    assert c in list(H.comps(r^s)) and z in [r^c,s^c]
    assert r in hist[t-1].values() and s in hist[t-1].values()
    assert k not in hist[t] or H.key(hist[t][k])>H.key(z)
    print('same finals',H.reference(True)==H.reference(False)==hist[max(hist)])
