// Random diagnostics only. Skip ties by explicitly checking all relevant ordinary
// optima, with an additional skip if any two full matching costs coincide.
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
using namespace std;
using Bits=unsigned __int128;
using E=pair<int,int>;
int N,B,seed,iters,den;
int id[20][20],w[160]; E ed[160]; int m;
mt19937 rng;
struct Match{long long val;Bits S;bool operator<(const Match&x)const{return val<x.val;}};
Match dp[1<<16];
vector<Match> pm;
Bits seen; bool hasTie; bool dt[1<<16];
long long inf=(1ll<<60);
int pop(Bits x){return __builtin_popcountll(x)+__builtin_popcountll(x>>64);}
int first(Bits x){return (unsigned long long)x?__builtin_ctzll(x):64+__builtin_ctzll(x>>64);}
void filldp(){
    seen=0;hasTie=false;dp[0]={0,0};
    for(int s=1;s<(1<<N);s++){
        if(__builtin_popcount(s)%2)continue;
        int i=__builtin_ctz(s);
        Match best{inf,0}; dt[s]=false;
        for(int a=s&(s-1);a;a&=a-1){
            int j=__builtin_ctz(a),e=id[i][j];
            if(!w[e])continue;
            Match b=dp[s^(1<<i)^(1<<j)];
            if(b.val+w[e]<best.val){
                best={b.val+w[e],b.S|(Bits(1)<<e)};
                dt[s]=dt[s^(1<<i)^(1<<j)];
            }else if(b.val+w[e]==best.val)dt[s]=true;
        }
        dp[s]=best;
        if(__builtin_popcount(s)>=N-2*B){seen|=best.S; hasTie|=dt[s];}
    }
}
void findpm(int s,long long cost,Bits mask){
    if(!s){pm.push_back({cost,mask});return;}
    int i=__builtin_ctz(s);
    for(int a=s&(s-1);a;a&=a-1){
        int j=__builtin_ctz(a),e=id[i][j];
        if(w[e] && dp[s^(1<<i)^(1<<j)].val<inf)findpm(s^(1<<i)^(1<<j),cost+w[e],mask|(Bits(1)<<e));
    }
}
void printbits(Bits S){for(;S;S&=S-1){auto [x,y]=ed[first(S)];printf(" %d-%d",x,y);}puts("");}
int main(int argc,char**argv){
    if(argc!=6)return 2;
    N=atoi(argv[1]);B=atoi(argv[2]);seed=atoi(argv[3]);iters=atoi(argv[4]);den=atoi(argv[5]);
    if(N<4||N>16||N%2||B<0)return 2;
    rng.seed(seed);
    for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){
        id[i][j]=id[j][i]=m;ed[m++]={i,j};
    }
    int opt=-1;
    long long stats[10]={};
    for(int it=0;it<iters;it++){
        for(int e=0;e<m;e++){
            auto [i,j]=ed[e];
            w[e]=(j==i+1 || (i==0&&j==N-1) || int(rng()%100)<den)? 1+int(rng()%100000000):0;
        }
        filldp();if(hasTie)continue;
        pm.clear();findpm((1<<N)-1,0,0);sort(pm.begin(),pm.end());
        for(size_t j=1;j<pm.size();++j)hasTie|=pm[j-1].val==pm[j].val;
        if(hasTie)continue;
        Bits basis[128]={};
        int mx=0;
        for(Match M:pm){
            Bits s=M.S^pm[0].S;
            while(s && basis[first(s)])s^=basis[first(s)];
            if(!s)continue;
            basis[first(s)]=s;
            int k=pop(M.S & ~seen);mx=max(mx,k);
            if(k>opt){
                opt=k;printf("N=%d it=%d k=%d pm=%zu\n",N,it,k,pm.size());
                if(k>=2){
                    for(int i=0;i<m;i++)printf("%d,",w[i]);puts("");
                    printbits(pm[0].S);printbits(M.S);printbits(M.S & ~seen);printbits(s);
                }
                fflush(stdout);
            }
        }
        stats[mx]++;
    }
    for(int i=0;i<=opt;i++)printf("%d:%lld ",i,stats[i]);puts("");
}

