// Build sparse DAGs from d trace words and extra arcs; screen all
// prefix and suffix marking spans with a prime field evaluation.
#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <vector>
#include <random>
#include <cassert>
using namespace std;
mt19937 G(98112);
int rnd(int n){return int(G()%n);}
const int mod=1000003,N=25;
using Row=array<int,N*N>;
struct Arc{int u,v,r,w;};
int R[N][N],D,n; vector<Arc> arc;vector<int> path[N];
Row p[N],q[N];
void add(int u,int v,int r){
    if(R[u][v]>=0)return;
    R[u][v]=r;arc.push_back({u,v,r,rnd(mod-1)+1});
}
void feed(Row& target,const Row& prev,int r,int w){
    for(int i=0;i<D*(n-r);i++)
        target[i+D*r]=(target[i+D*r]+1LL*prev[i]*w)%mod;
}
struct Basis{
    int len=0,h[N];
    Row b[N];
    bool insert(Row row){
        for(int l=0;l<len;l++){
            int k=h[l],u=row[k];
            if(!u)continue;
            int w=b[l][k];
            for(int i=0;i<n*D;i++) row[i]=(1LL*row[i]*w-1LL*b[l][i]*u)%mod;
        }
        for(int i=0;i<n*D;i++) if(row[i]){
            h[len]=i;b[len++]=row;
            return true;
        }
        return false;
    }
};
int marker(const vector<int>& P,int rev,int& hard){
    Basis f;
    int ans=0,last=-1;
    for(int t=0;t<(int)P.size();t++){
        int u=P[rev?t:P.size()-1-t];
        if(!t || (rev?R[last][u]:R[u][last])){
            f.len=0;
            ans|=1<<u;
            if(t)ans|=1<<last;
        }else if(f.insert(rev?q[u]:p[u])){
            ans|=1<<last;hard|=1<<u;
            last=u;
            continue;
        }else{last=u;continue;}
        f.insert(rev?q[u]:p[u]);
        last=u;
    }
    return ans;
}
int memo[1<<19];int cycle[1<<19];int iter=0;
// Bitset of red totals on vertex-disjoint extensions of the frontier mask.
int reach(int mask){
    if(cycle[mask]==iter)return memo[mask];
    int u=__builtin_ctz(mask),ans=0;
    if(u>=n-D)return 1;
    for(int v=max(u+1,D);v<n;v++)
        if(!(mask&(1<<v))&&R[u][v]>=0)ans|=reach(mask^(1<<u)^(1<<v))<<R[u][v];
    cycle[mask]=iter;
    return memo[mask]=ans;
}
void print(int cost,int marked[],int hard[]){
    cout<<"n d k feasible "<<n<<" "<<D<<" "<<cost<<" "<<reach((1<<D)-1)<<"\n";
    sort(arc.begin(),arc.end(),[](Arc a,Arc b){return make_pair(a.u,a.v)<make_pair(b.u,b.v);});
    for(auto a:arc)cout<<a.u<<","<<a.v<<","<<a.r<<" ";
    cout<<"\n";
    for(int j=0;j<D;j++){
        for(int v:path[j])cout<<v<<((marked[j]>>v&1)?"*":((hard[j]>>v&1)?"!":""))<<" ";
        cout<<"\n";
    }
    cout.flush();
}
int main(int argc,char**argv){
    int limit=argc>1?atoi(argv[1]):500000; int mode=argc>3?atoi(argv[3]):0;
    if(argc>2)G.seed(atoi(argv[2]));
    // mode 0 basic, 1 prefix only, 2 extra arcs blue, 3,6 allow one
    // trace through a shared vertex to use adjacent red arcs (6 prefix only).
    assert(mode==0||mode==1||mode==2||mode==3||mode==6);
    int screened=0,soft=0,disjoint=0;
    for(iter=1;iter<=limit;iter++){
        D=2+rnd(4);n=2*D+3+rnd(17-2*D-2);
        for(int i=0;i<n;i++){p[i].fill(0);q[i].fill(0);fill(R[i],R[i]+n,-1);}
        arc.clear();
        for(int j=0;j<D;j++){
            path[j]={j};
            p[j][j]=q[n-D+j][j]=1;
        }
        int conflicts=0,single=0,owner[N]={};
        for(int v=D;v<n-D;v++){
            int j=rnd(D);
            path[j].push_back(v);owner[v]=j;
            if(rnd(4)==0||(!conflicts&&v==n-D-1)){
                int k=(j+1+rnd(D-1))%D;
                path[k].push_back(v);conflicts++;
                if(!rnd(6)&&D>2){
                    int l=rnd(D);
                    if(l!=j&&l!=k)path[l].push_back(v);
                }
            }else single|=1<<v;
        }
        int redprob=rnd(70),cost=0;
        for(int j=0;j<D;j++){
            path[j].push_back(n-D+j);
            for(int i=1;i<(int)path[j].size();i++){
                int u=path[j][i-1],v=path[j][i];
                bool own=mode==3 || mode==6;
                int r=(((single>>u&1)||u<D||(own&&owner[u]==j))&&((single>>v&1)||v>=n-D||(own&&owner[v]==j))&&rnd(100)<redprob);
                if(R[u][v]>=0)r=R[u][v];
                add(u,v,r);
                cost+=r;
            }
        }
        if(!cost && mode!=3)continue;
        int pct=rnd(40)+3;
        for(int u=0;u<n-D;u++)for(int v=max(u+1,D);v<n;v++)
            if(rnd(100)<pct)add(u,v,mode==2?0:rnd(100)<redprob);
        if(reach((1<<D)-1)>>cost&1)continue;
        screened++;
        int marked[N]={},hard[N]={};
        for(int u=0;u<n;u++)for(auto a:arc)if(a.u==u)feed(p[a.v],p[u],a.r,a.w);
        for(int v=n-1;v>=0;v--)for(auto a:arc)if(a.v==v)feed(q[a.u],q[v],a.r,a.w);
        int S=0,T=0;bool bad=false,weak=false;
        for(int j=0;j<D;j++){
            int first=marker(path[j],0,hard[j]);
            marked[j]=(mode==1||mode==6)?first:(first|marker(path[j],1,hard[j]));
            hard[j]|=marked[j];
            if(S&marked[j]){bad=true;break;}
            S|=marked[j];if(T&hard[j])weak=true;T|=hard[j];
        }
        if(!bad){
            if(!weak || soft++<5)print(cost,marked,hard);
            if(!weak&&++disjoint>=3)break;
        }
    }
    cout<<"missing, soft, hard "<<screened<<" "<<soft<<" "<<disjoint<<"\n";
}
