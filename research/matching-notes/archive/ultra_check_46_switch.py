from ultra_check_46_hunt import *
def shapes(k):
    def gen(U):
        if not U:yield [];return
        for j in range(1,len(U)):
            for r in gen(U[1:j]+U[j+1:]):yield [(U[0],U[j])]+r
    def form(D,m,sign):
        return tuple(sorted(tuple(sorted(((x*sign+m)%(2*k),(y*sign+m)%(2*k)))) for x,y in D))
    for D in gen(list(range(2*k))):
        if not tree(D):continue
        if any(form(D,m,s)<tuple(D) for s in (1,-1) for m in range(2*k)):continue
        yield D

def switches(k,s):
    ds=list(shapes(k))
    print('dihedral',k,len(ds),flush=True)
    for D in ds:
        for i,j in exc(D):
            x,y=D[i];a,b=D[j]
            for e,f in [((x,a),(y,b)),((x,b),(y,a))]:
                V=D[:];V[i]=e;V[j]=f
                for l in range(k):
                    if l in (i,j):continue
                    for w in (i,j):
                        if tree(V) and tuple(sorted((l,w))) not in exc(V):continue
                        for u,t in product((1,-1),repeat=2):
                            g=G(D)
                            A=[g.choice(m,{i:1,j:u,l:2}[m]) if m in (i,j,l) else g.choice(m) for m in range(k)]
                            B=[g.path(V[h],(2*t,) if h==w else ()) for h in (i,j)]
                            g.run(A,[((i,j),B)],s)
if __name__=='__main__':
    s=Counter()
    for k in (4,5,6,7):
        switches(k,s)
        print('examined',k,s,flush=True)
