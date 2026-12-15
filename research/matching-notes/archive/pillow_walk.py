from pillow_all import *
def walk(B):
    A=sorted(B);B=list(B)
    edges=[{x:list(C[max(0,i-1):i])+list(C[i+1:i+2]) for i,x in enumerate(C)} for C in (A,B)]
    front={(A[-1],1)}
    seen=set()
    while front:
        yield front
        seen|=front
        front={(y,1-c) for x,c in front for y in edges[c][x]}-seen
def reach(B):
    for i,F in enumerate(walk(B),1):
        if (B[-1],1) in F:return i
    return 999
if __name__=='__main__':
    for m in range(1,12):
        ex=[]
        for B in set(planar(m)):
            a=oddmin(B);b=reach(B)
            if a!=b:ex.append((B,a,b))
        print(m,len(ex),ex[:2],flush=True)
