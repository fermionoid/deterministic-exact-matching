from phase_hom import *

def core(n,bits,q=None,rot=0):
    # all tracks hit X,Y-common H in same order. Other contacts opposite orientation. Pressure signs uniform per pair.
    seq=track_orders(n,bits)
    loc=[row[:n-1-i]+[i]+row[n-1-i:] if bits&4 else row[:i]+[i]+row[i:] for i,row in enumerate(seq)]
    pairs=list(combinations(range(n),2))
    m=len(pairs)
    choices=[]
    for i,row in enumerate(loc):
        T=[[],[]]
        for p in product((0,1),repeat=n+1):
            mask=0
            coeff=[]
            for x,y,j in zip(p,p[1:],row):
                k=pairs.index(tuple(sorted((i,j)))) if i!=j else m
                sign=j<i
                mask|=x<<(2*k+sign) | y<<(2*k+1-sign)
                if x!=y:coeff.append((1+n+(2*k+sign if i!=j else 2*m+i),x-y))
            if p[-1]:coeff.append((1+i,1))
            T[p[0]].append((p[-1],mask,tuple(coeff)))
        T[1].append((1,0,()))
        if q is not None:
            qr=[i]+track_orders(n,q)[i]
            for path in product((0,1),repeat=n):
                p=path[-1:]+path
                if not any(p) or all(p):continue
                mask=0
                coeff=[]
                for x,y,j in zip(p,p[1:],qr):
                    k=pairs.index(tuple(sorted((i,j)))) if i!=j else m
                    sign=(j<i) ^ (i!=j and (rot>>(j<i))&1)
                    mask|=x<<(2*k+sign) | y<<(2*k+1-sign)
                    if x!=y:coeff.append((1+n+2*m+n+(2*k+(j<i) if i!=j else 2*m+i),x-y))
                if p[-1]:coeff.append((1+i,1))
                T[1].append((1,mask,tuple(coeff)))
        choices.append(T)
    def gen(i,ports,first,curr,row):
        if i==n:
            if first==curr and not (ports^(ports>>1))&((4**(m+1)-1)//3):yield row
            return
        e=sum(4**pairs.index((j,i)) for j in range(i))
        for t,mask,coeff in choices[i][curr]:
            if mask&ports:continue
            b=ports|mask
            if (b^(b>>1))&e:continue
            yield from gen(i+1,b,first,t,row+coeff)
    for first in (0,1):
        yield from gen(0,0,first,first,((0,1),) if first else ())

if __name__=="__main__":
    for n in [3,4,5,6]:
        for b in range(8):
            S=list(core(n,b))
            print(n,b,len(S),[label for label in [0,2] if feasible(S,n,label)],flush=True)
