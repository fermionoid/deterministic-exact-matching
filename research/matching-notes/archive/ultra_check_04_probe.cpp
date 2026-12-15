#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <random>
#include <vector>
using namespace std;
using U = uint64_t;
const int INF = 1000000000;
struct PM { int c; U m;
    bool operator<(const PM& x)const{ return c!=x.c? c<x.c:m<x.m; }
};
const int N=20;
int n,m,all;
int adj[N], id[N][N],u[64],v[64],w[64];
mt19937 rng(410023);
int R(int h){return rng()%h;}
int pick(int &mask){int i=__builtin_ctz(mask);mask&=mask-1;return i;}
int pop(U &mask){int i=__builtin_ctzll(mask);mask&=mask-1;return i;}
void init(int size) {
    n=size; m=0;all=(1<<n)-1;
    for(int i=0;i<n;i++)adj[i]=0;
}
void edge(int i,int j,int c) {
    if((adj[i]>>j&1)||m>=64)return;
    adj[i]|=1<<j;adj[j]|=1<<i;id[i][j]=id[j][i]=m;
    u[m]=i;v[m]=j;w[m++]=c;
}
vector<PM> pms;
void enumerate(int mask,int cost,U z) {
    if(!mask){pms.push_back({cost,z});return;}
    int i=pick(mask);
    int a=mask&adj[i];
    while(a){
        int j=pick(a),e=id[i][j];
        enumerate(mask^(1<<j),cost+w[e],z|(1ULL<<e));
    }
}
int epoch=0, tag[1<<N]={};
PM mem[1<<N];
PM cheapest(int mask) {
    if(!mask)return {0,0};
    if(tag[mask]==epoch)return mem[mask];
    int origin=mask;
    int i=pick(mask);int a=mask&adj[i];
    PM best{INF,0};
    while(a){
        int j=pick(a), e=id[i][j];
        PM sub=cheapest(mask^(1<<j)); if(sub.c==INF)continue;
        sub.c+=w[e];sub.m|=1ULL<<e;
        if(sub<best)best=sub;
    }
    tag[origin]=epoch;
    return mem[origin]=best;
}
bool rebuilt(U x,U y) {
    // With strict costs a new parity direction can be represented only by X+Y.
    U ef=x|y;
    while(ef){
        int e=pop(ef),a=u[e],b=v[e];
        U ff=ef;
        while(ff){
            int f=pop(ff);
            for(int d=0;d<2;d++){
                int i=d?v[f]:u[f],j=d?u[f]:v[f];
                if(i==a||j==b)continue;
                PM p=cheapest(all^(1<<a)^(1<<i)),q=cheapest(all^(1<<b)^(1<<j));
                if(p.c==INF||q.c==INF)continue;
                U E=(1ULL<<e)|(1ULL<<f);
                if((p.m^q.m^E)==(x^y) && (p.m|q.m|E)==(x|y))return true;
            }
        }
    }
    return false;
}
long long count_no_pair=0, trials=0;
int maxk=0;
bool search(int wanted=2) {
    pms.clear();enumerate(all,0,0); if(pms.empty())return false;
    sort(pms.begin(),pms.end());
    U seen[64]={}, basis[64]={},x=pms[0].m;
    ++epoch;++trials;
    for(auto y:pms){
        U z=y.m^x;
        while(z){
            int j=__builtin_ctzll(z);
            if(!basis[j]) {basis[j]=z;break;}
            z^=basis[j];
        }
        bool old=true;
        U mask=y.m;
        while(mask){
            int i=pop(mask);
            if(wanted==2 ? (y.m&~seen[i])!=0:seen[i]==0)old=false;
            seen[i]|=y.m;
        }
        if(old && z) {
            ++count_no_pair;
            if(!rebuilt(x,y.m)) {
                printf("FOUND force=%d n=%d m=%d trials=%lld candidates=%lld x=%llu y=%llu cost=%d\n",wanted,n,m,trials,count_no_pair,(unsigned long long)x,(unsigned long long)y.m,y.c);
                for(int i=0;i<m;i++)printf("(%d,%d,%d),",u[i],v[i],w[i]);
                puts("");fflush(stdout);return true;
            }
        }
    }
    return false;
}
int main(int argc,char**argv){
    int wanted=argc>1?atoi(argv[1]):2;
    int reps=argc>2?atoi(argv[2]):100000;
    for(int run=0;run<reps;run++){
        int k=5+R(4);
        init(2*k);
        int density=10+R(k==5?72:k==6?54:k==7?37:27);
        int mode=R(5);
        for(int i=0;i<n;i++)edge(i,(i+1)%n,R(65)-32);
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)
            if(R(100)<density)edge(i,j,R(65)-32);
        if(mode==1)for(int i=0;i<m;i++)w[i]=R(2);
        if(mode==2)for(int i=0;i<m;i++)w[i]=i<n&&i%2==0?1:0;
        if(mode==3)for(int i=0;i<m;i++)w[i]=R(4);
        if(mode==4)for(int i=0;i<m;i++)w[i]=(i<n&&i%2==0?30:0)+R(30);
        if(search(wanted))return 0;
        if((run+1)%50000==0) {printf("trials=%lld candidates=%lld\n",trials,count_no_pair);fflush(stdout);}
    }
    printf("done trials=%lld candidates=%lld\n",trials,count_no_pair);
    return 0;
}
