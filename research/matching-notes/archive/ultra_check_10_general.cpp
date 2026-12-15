// Small arbitrary loopless graphs. Search unions of cycles that exclude every pair of M edges.
// Vertex 2i is matched to 2i+1. Switch M labels to zero. Every non-M edge is a free variable.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
using namespace std;
using U = __uint128_t;
using W = unsigned;
const int N=8;
int n,g,from[128],to[128],id[2*N][2*N],ec;
W all;
int first(U a){return (uint64_t)a?__builtin_ctzll((uint64_t)a):64+__builtin_ctzll((uint64_t)(a>>64));}
U bit(int j){return U(1)<<j;}
struct Cycle{U edges,opposite;W sites;};
vector<Cycle> misses[N][N];
void candidates(){
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)misses[i][j].clear();
    for(int k=g;k<=n-2;k++)for(W s=1;s<=all;s++)if(__builtin_popcount(s)==k){
        int a[N],b[N],r=0;
        for(int i=0;i<n;i++)if((s>>i)&1)a[r++]=i;
        do{
            if(a[1]>a[k-1])continue;
            for(int sig=0;sig<(1<<k);sig++){
                U m=0,z=0;
                for(int t=0;t<k;t++)b[t]=2*a[t]+((sig>>t)&1);
                for(int t=0;t<k;t++){
                    int u=b[t],v=b[(t+1)%k]^1;
                    m|=bit(id[u][v]);z|=bit(id[u^1][v^1]);
                }
                for(int i=0;i<n;i++)if(!(s>>i&1))for(int j=i+1;j<n;j++)if(!(s>>j&1))
                    misses[i][j].push_back({m,z,s});
            }
        }while(next_permutation(a+1,a+k));
    }
}
vector<W> supports;
struct State{
    W adj[2*N],pins[N];
    U graph,base[128];
    bool add(W sites,U m,int old){
        if(__builtin_popcount(sites)<g)return false;
        for(int i=0;i<old;i++)if(!(supports[i]&sites))return false;
        U r=m|bit(127);
        while(r && r!=bit(127)){
            int j=first(r);
            if(!base[j]){base[j]=r;break;}
            r^=base[j];
        }
        if(r==bit(127))return false;
        for(W a=all^sites;a;a&=a-1)pins[__builtin_ctz(a)]&=sites;
        supports.push_back(sites);
        return true;
    }
    bool cycles(int at,int target,W sites,U m,int old){
        for(W a=adj[at];a;a&=a-1){
            int v=__builtin_ctz(a);
            U mm=m|bit(id[at][v]);
            if(v==target){
                if(!add(sites,mm,old))return false;
            }else if(!(sites&(1u<<(v/2)))){
                if(!cycles(v^1,target,sites|(1u<<(v/2)),mm,old))return false;
            }
        }
        return true;
    }
    bool insert(U mask){
        for(U a=mask&~graph;a;a&=a-1){
            int i=first(a),u=from[i],v=to[i];
            if(!cycles(v^1,u^1,(1u<<(u/2))|(1u<<(v/2)),bit(i),supports.size()))return false;
            adj[u]|=1u<<v;adj[v]|=1u<<u;
            graph|=bit(i);
        }
        return true;
    }
};
long long nodes,tries;
vector<U> forbidden;
void search(const State& st){
    ++nodes;
    int a=0;
    while(a<n&&!st.pins[a])++a;
    if(a==n){
        printf("FOUND n=%d g=%d\n",n,g);
        for(U e=st.graph;e;e&=e-1)printf("(%d,%d) ",from[first(e)],to[first(e)]);
        puts("");exit(0);
    }
    int b=__builtin_ctz(st.pins[a]);
    if(b<=a)abort();
    int mark=forbidden.size();
    for(auto c:misses[a][b]){
        if(c.opposite&st.graph)continue;
        if(any_of(supports.begin(),supports.end(),[&](W t){return !(c.sites&t);}))continue;
        U m=st.graph|c.edges;
        if(any_of(forbidden.begin(),forbidden.end(),[&](U t){return !(t&~m);}))continue;
        ++tries;
        int old=supports.size();
        State child=st;
        if(child.insert(c.edges)){
            search(child);
            forbidden.push_back(c.edges);
        }
        supports.resize(old);
    }
    forbidden.resize(mark);
}
int main(int argc,char**argv){
    for(n=argc>1?atoi(argv[1]):5;n<=(argc>2?atoi(argv[2]):6);n++){
        if(n<5||n>N)return 1;
        ec=0;all=(1u<<n)-1;
        for(int u=0;u<2*n;u++)for(int v=u+1;v<2*n;v++)if(u/2!=v/2){
            id[u][v]=id[v][u]=ec;from[ec]=u;to[ec++]=v;
        }
        for(g=3;g<=n-2;g++){
            candidates();
            nodes=tries=0;supports.clear();forbidden.clear();
            State st{};
            U m=0;
            for(int i=0;i<n;i++)st.pins[i]=all^(1u<<i);
            for(int i=0;i<g;i++)m|=bit(id[2*i+1][2*((i+1)%g)]);
            if(!st.insert(m))abort();
            search(st);
            printf("n=%d g=%d nodes=%lld tries=%lld\n",n,g,nodes,tries);fflush(stdout);
        }
    }
}
