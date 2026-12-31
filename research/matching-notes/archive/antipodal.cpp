// Exhaustive on each sampled graph. Challenges two compulsory edges.
#include <cstdlib>
#include <cstdio>
#include <algorithm>
#include <vector>
#include <random>
#include <cassert>
using namespace std;
using bits=unsigned __int128;
int countb(bits a){return __builtin_popcountll(a)+__builtin_popcountll(a>>64);}
int pos(bits a){return (uint64_t)a?__builtin_ctzll(a):__builtin_ctzll(a>>64)+64;}
struct E{int u,v,w;};
vector<E> ed;
int n;
bits inc[24],bit[24][24],basis[128],seen[128];
struct M{long long w;bits x;bool operator<(const M&b)const{return w!=b.w?w<b.w:x<b.x;}};
vector<M> pm;
void rec(int mask,bits y,long long w){
    if(!mask){pm.push_back({w,y});return;}
    int i=__builtin_ctz(mask);mask^=1<<i;
    for(int b=mask;b;b&=b-1){
        int j=__builtin_ctz(b);
        bits r=bit[i][j];
        if(r) rec(mask^(1<<j),y|r,w+ed[pos(r)].w);
    }
}
bits comp(bits y){
    bits z=0,r=y&-y;
    while(r){
        bits b=r&-r;
        z|=b;
        auto e=ed[pos(b)];
        r=(r|inc[e.u]|inc[e.v])&y&~z;
    }
    return z;
}
int trial(int maxpm,bool verbose,bool checkmixed){
    sort(pm.begin(),pm.end());
    fill(basis,basis+128,0);fill(seen,seen+128,0);
    for(int j=0;j<(int)pm.size()&&j<maxpm;j++){
        bits b=pm[j].x;
        while(b&&basis[pos(b)])b^=basis[pos(b)];
        if(!b)continue;
        basis[pos(b)]=b;
        if(!j)continue;
        if(pm[j].w==pm[j-1].w || (j+1<(int)pm.size()&&pm[j].w==pm[j+1].w))continue;
        bits C=pm[j].x^pm[0].x;
        if(countb(C)<6)continue;
        assert(comp(C)==C);
        for(int i=0;i<j;i++){
            for(int k=0;k<i && pm[k].w+pm[i].w<pm[j].w+pm[0].w;k++){
                if(!checkmixed && k)break;
                bits y=pm[k].x^pm[i].x;
                if(countb(y&C)<2)continue;
                while(y){
                    bits z=comp(y);y^=z;
                    for(bits r=z&C;r;r&=r-1)seen[pos(r)]|=z;
                }
            }
        }
        int miss=0;
        for(bits r=C;r;r&=r-1)miss+=countb(C&~seen[pos(r)]);
        if(!miss){
            printf("failed v%d edges%d pm%zu j%d length%d\n",n,(int)ed.size(),pm.size(),j,countb(C));
            if(verbose){
                for(auto e:ed)printf("%d %d %d\n",e.u,e.v,e.w);
                for(int i=0;i<=j;i++){
                    printf("%d %lld :",i,pm[i].w);
                    for(bits a=pm[i].x;a;a&=a-1)printf(" %d",pos(a));
                    printf("\n");
                }
            }
            return 0;
        }
    }
    return 1;
}
int main(int argc,char**argv){
 n=atoi(argv[1]);int num=atoi(argv[2]),dens=atoi(argv[3]),seed=atoi(argv[4]);
 bool bip=atoi(argv[5]),mixed=atoi(argv[6]);
 mt19937 r(seed);int queries=0;
 for(int it=0;it<num;it++){
    ed.clear();pm.clear();fill(inc,inc+n,0);
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
        bit[i][j]=0;
        if(bip&&!((i^j)&1))continue;
        if((j==i+1||(i==0&&j==n-1))||int(r()%100)<dens){
            bits e=bits(1)<<ed.size();
            bit[i][j]=e;inc[i]|=e;inc[j]|=e;
            ed.push_back({i,j,int(r()%100000000)});
        }
    }
    rec((1<<n)-1,0,0);
    if(!trial(100,true,mixed)){printf("seed %d it %d\n",seed,it);return 0;}
    queries+=min((int)pm.size(),100);
 }
 printf("no v%d n%d d%d q%d\n",n,num,dens,queries);
}
