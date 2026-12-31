// Search for forced-size >= 4, allowing *any* subset F of the lifted base.
#include <algorithm>
#include <array>
#include <iostream>
#include <vector>
#include <random>
#include <cstdlib>
using namespace std;
using W=__uint128_t;
int first(W q){return uint64_t(q)?__builtin_ctzll(uint64_t(q)):64+__builtin_ctzll(uint64_t(q>>64));}
int n;
const W C=W(1)<<127;
struct Space{
    W piv[128]={};
    vector<W> basis;
    bool add(W q){
        while(q&&q!=C){
            int j=first(q);
            if(!piv[j]){piv[j]=q;basis.push_back(q);return true;}
            q^=piv[j];
        }
        return q==0;
    }
};
vector<pair<int,int>> graph;
vector<pair<int,int>> adj[64];
vector<int> masks,need;
Space rows[32];
int forbidden;
int countPM;
void visit(uint64_t U,int diff,W pm){
    if(!U){
        countPM++;
        if(!diff)return;
        masks.push_back(diff);
        if(__builtin_popcount(diff)<=3)forbidden|=diff;
        for(int u=diff&~forbidden;u;u&=u-1){
            int j=__builtin_ctz(u);
            if(!rows[j].add(pm|C))abort();
        }
        return;
    }
    int i=__builtin_ctzll(U);
    U^=1ull<<i;
    for(auto [j,e]:adj[i])if((U>>j)&1){
        int add=e<n?0:((1<<(i/2))|(1<<(j/2)));
        visit(U^(1ull<<j),diff|add,e<n?pm:pm|(W(1)<<e));
    }
}
long long calls=0;
bool solve(int F,int free,const Space& curr){
    calls++;
    int branch=-1,best=999;
    for(int mask:need)if(!(mask&F)){
        int candidates=mask&free;
        if(!candidates)return false;
        int c=__builtin_popcount(candidates);
        if(c<best){branch=candidates;best=c;}
    }
    if(branch<0){
        cout<<"FOUND Fmask "<<F<<" n "<<n<<" PM "<<countPM<<endl;
        for(auto [u,v]:graph)cout<<"("<<u<<","<<v<<"),";cout<<endl;
        return true;
    }
    for(int b=branch;b;b&=b-1){
        int t=b&-b;free^=t;
        Space more=curr;
        bool ok=true;
        for(W q:rows[__builtin_ctz(t)].basis)if(!more.add(q)){ok=false;break;}
        if(ok&&solve(F|t,free,more))return true;
    }
    return false;
}
bool audit(){
    for(int i=0;i<2*n;i++)adj[i].clear();
    for(int i=0;i<n;i++)rows[i]=Space();
    for(int e=0;e<graph.size();e++){
        auto [u,v]=graph[e];
        adj[u].emplace_back(v,e);
        adj[v].emplace_back(u,e);
    }
    forbidden=countPM=0;masks.clear();need.clear();
    visit((1ull<<(2*n))-1,0,0);
    int free=((1<<n)-1)^forbidden;
    if(__builtin_popcount(free)<4)return false;
    sort(masks.begin(),masks.end());masks.erase(unique(masks.begin(),masks.end()),masks.end());
    for(int i=0;i<n;i++)for(int j=0;j<i;j++)for(int h=0;h<j;h++){
        int T=(1<<i)|(1<<j)|(1<<h),opt=0;
        for(int m:masks)if(!(m&T)){opt|=m;if((opt|T)==(1<<n)-1)break;}
        if(!(opt&free))return false;
        need.push_back(opt&free);
    }
    sort(need.begin(),need.end());need.erase(unique(need.begin(),need.end()),need.end());
    return solve(0,free,Space());
}
int main(int argc,char**argv){
    int d=atoi(argv[1]);
    if(d<2||d>4)return 2;
    n=7*d;
    vector<pair<int,int>> B={{0,1},{2,3},{4,5},{6,7},{8,9},{10,11},{12,13},
        {0,9},{0,11},{1,5},{1,6},{2,6},{2,7},{2,8},{3,10},{3,11},{3,12},{4,12},{4,13},{5,8},{6,13},{7,8},{9,11},{10,12}};
    int L[]={12,13,14,15,17,18,19,20,21,22,23};
    int repeat=d==2?2048:atoi(argv[2]);
    mt19937_64 rng(26026);
    for(int m=0;m<repeat;m++){
        int pp[24][4];
        for(auto &p:pp)for(int i=0;i<d;i++)p[i]=i;
        for(int j=0;j<11;j++){
            if(d==2){if(m>>j&1)swap(pp[L[j]][0],pp[L[j]][1]);}
            else shuffle(pp[L[j]],pp[L[j]]+d,rng);
        }
        graph.clear();
        for(int e=0;e<B.size();e++){
            auto [u,v]=B[e];
            for(int j=0;j<d;j++)graph.emplace_back(2*((u/2)*d+j)+(u&1),2*((v/2)*d+pp[e][j])+(v&1));
        }
        if(audit()){cout<<"sample "<<m<<endl;return 0;}
    }
    cout<<"degree "<<d<<" tested "<<repeat<<" calls "<<calls<<" none"<<endl;
}
