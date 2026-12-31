from rect_price import *
import sys
def parse(r):
    A=r.strip().split()[2:]
    return tuple(tuple(tuple(map(int,e.split(','))) for e in C.strip(';').split(';')) for C in A)
if __name__=='__main__':
    count=0
    for file in sys.argv[1:]:
        for line in open(file):
            L=parse(line)
            h=price(L)
            if h is not None:
                print('false',h,L,flush=True)
                break
            count+=1
            if count%10==0:print(count,flush=True)
    print('pass',count)
