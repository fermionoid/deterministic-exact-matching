// Half-turn invariant diagrams, all supports of size 0 mod 4.
// Use the same compressed successor oracle as in ultra_check_207_scan.cpp.
#define main general_main
#include "ultra_check_207_scan.cpp"
#undef main
vector<array<int,20>> shape;
array<int,20> temp;
int r;
void pairings(unsigned open){
    if(!open) {
        int x=0,t=0;
        do{x=(temp[x]+1)%r;t++;}while(x);
        if(t==r)shape.push_back(temp);
        return;
    }
    int x=__builtin_ctz(open);
    open^=1u<<x;
    for(unsigned left=open;left;left&=left-1){
        int y=__builtin_ctz(left);
        temp[x]=y;temp[y]=x;
        pairings(open^(1u<<y));
    }
}
void support(unsigned a){
    unsigned b=0;
    for(int i=0;i<n;i++)if((a>>i)&1)b|=1u<<(n-1-i);
    int stab=0;
    unsigned full=(1u<<n)-1;
    for(unsigned match:{a,b})for(int j=0;j<n;j++) {
        unsigned c=((match<<j)&full)|(match>>(n-j));
        if(c<a)return;
        if(c==a)stab++;
    }
    int u[20],v[20],k=0;
    for(int i=0;i<n;i++) {
        if(i%2)v[i]=i/2;else v[i]=(i+n)/2;
        if(a>>i&1)u[k++]=i;
        p[i]=(i+n/2)%n;
    }
    uint64_t orbit=2*n/stab;
    for(const auto& t:shape){
        for(int i=0;i<r;i++)p[(v[u[i]]+(n+1)/2)%n]=v[u[t[i]]];
        raw+=orbit;
        if(!tour(0)||!tour(1))abort();
        test();
    }
}
int main(int argc,char**argv){
    trace=0;min_k=2;
    int last=argc>1?atoi(argv[1]):17;
    for(int m=5;m<=min(last,19);m+=2){
        init(m);
        for(r=4;r<n;r+=4){
            shape.clear();pairings((1u<<r)-1);
            for(unsigned a=0;a<1u<<n;a++)if(__builtin_popcount(a)==r)support(a);
        }
        report();
    }
}
