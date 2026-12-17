from antipodal_mip import *
X,Y=cycle(6)
R=[((1, 10), 18000.0, 1), ((1, 8), -0.0, 1), ((0, 3), 18000.0, 0), ((3, 10), 18000.0, 1), ((2, 5), 18000.0, 0), ((0, 5), 1502.25, 0), ((4, 7), 18000.0, 0), ((2, 7), 2002.0, 0), ((6, 9), 18000.0, 0), ((4, 9), 18000.0, 0), ((8, 11), 18000.0, 0), ((6, 11), 18000.0, 0), ((5, 11), 18000.0, 1), ((3, 9), -11999.0, 1), ((8, 10), 18000.0, 1), ((2, 10), 11998.5, 1), ((0, 4), 14998.0, 1), ((1, 3), -10497.75, 0), ((3, 11), -11997.5, 1), ((2, 4), 18000.0, 0), ((1, 9), 18000.0, 0), ((4, 8), 10499.25, 1), ((7, 9), -8999.5, 1), ((9, 11), 18000.0, 0), ((0, 8), 18000.0, 1), ((0, 2), 18000.0, 1), ((6, 8), 18000.0, 0), ((2, 6), 13496.75, 1), ((5, 9), 18000.0, 1), ((2, 8), 18000.0, 0), ((3, 7), 18000.0, 1)]
R += [((3,5),-8995.5,0),((1,11),-12000.,1)]
W=dict.fromkeys(X,0)|dict.fromkeys(Y,4000)|{e:int(4*x) for e,x,b in R}
sg={e for e,x,b in R if b}|{Y[-1]}
def verify(W,verb=False):
    P=list(cycles(6,W))
    c=lambda M:sum(W[e] for e in M)
    for C in P:
        if set(C)!=set(Y):assert c(C)>24000*(len(set(C)&sg)%2),(C,c(C))
    T=[C for C in P if c(C)<24000]
    if any(not any(set(L)<=set(C) for C in T) for L in combinations(Y,2)):return False
    if verb:
        print(len(P),len(T),W,sg&W.keys())
        for C in T:
            if not any(set(C)&set(Y)<set(B)&set(Y) for B in T):
                print(c(C),[Y.index(e) for e in C if e in Y],set(C)-set(Y))
    return True

if __name__=='__main__':
    print(verify(W))
    for e,x,b in sorted(R,key=lambda item:-item[1]):
        v=W.pop(e)
        if not verify(W):W[e]=v
    verify(W,True)
