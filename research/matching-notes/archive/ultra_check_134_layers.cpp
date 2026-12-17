// Compute complete spectra up to rotations, no mod-g filtering in the enumeration.
// clang++ -O3 -std=c++17 ultra_check_134_layers.cpp -o ultra_check_134_layers
#include <cstdint>
#include <numeric>
#include <algorithm>
#include <cassert>
#include <iostream>
using U=uint64_t;
static int D,steps[64];
static U both,nvis;
static bool tilable(U y) {
    // Label 0 was kept. The B complement is a path subset.
    while(y) {
        U t=y&-y;
        if(!(y&(t<<1))) return false;
        y^=t*3;
    }
    return true;
}
static void visit(int first,int d,U y){
    ++nvis;
    if(tilable(y)) both|=1ULL<<d;
    for(int a=first;a+1<D;++a)
        visit(a+2,d+1,y|(1ULL<<steps[a])|(1ULL<<steps[a+1]));
}
int main() {
    int layers=0,reps=0;
    for(D=3;D<=37;D+=2) {
        for(int s=1;s<=D/2;s++) if(std::gcd(s,D)==1) {
            for(int j=0;j<D;j++) steps[j*s%D]=j;
            if(s>std::min(steps[1],D-steps[1])) continue;
            int g=D;
            for(int a=1;a<=D;a+=2)
                for(int b=1;b<=D;b+=2)
                    if ((a+s*b)%D==0 || (a-s*b)%D==0) g=std::min(g,std::max(a,b));
            both=nvis=0;
            visit(1,0,0);
            ++reps;
            for(int d=0;d<=D/2;++d) {
                ++layers;
                if (bool((both>>d)&1)!=(d%2==0||d>=g)) {
                    std::cout<<"counterexample D,s,g,d "<<D<<" "<<s<<" "<<g<<" "<<d<<std::endl;
                    return 1;
                }
            }
        }
        std::cout<<"D through "<<D<<" reps "<<reps<<" layers "<<layers<<std::endl;
    }
}

