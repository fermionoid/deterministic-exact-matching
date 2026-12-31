// Assumes the question for all strictly smaller sizes (with the same cap).
// Decouple geometry of the first change from class assignments.
// For every same-class pair one irreducible partition after changing
// the pairing must contain at least one new same-class exception.
#define main slow_main
#include "ultra_check_42_search.cpp"
#undef main
#include <cassert>
struct Filter:Instance{
 using Expect=vector<Edge>;
 Expect dep[MX][MX][2];
 bool maybe[MX][MX][2]={};
 int cls[MX]={},ori[MX]={};
 long long total=0;
 Filter(const Vec& X,int bound,int dist,int show0,int stop0):Instance(X,bound,dist,show0,stop0){
    for(int j=1;j<n;j++)for(int i=0;i<j;i++)if(!(R[i]&bit(j))){
        for(int b=0;b<2;b++){
            vector<Edge> V=arcs;
            if(b)swap(V[j].first,V[j].second);
            swap(V[i].second,V[j].second);
            for(auto &e:V)if(e.first>e.second)swap(e.first,e.second);
            auto &D=dep[i][j][b];
            split(V,D,i,j);
            maybe[i][j][b]=!D.empty();
        }
    }
    bool changed=true;
    while(changed){
        changed=false;
        for(int j=1;j<n;j++)for(int i=0;i<j;i++) for(int b=0;b<2;b++) if(maybe[i][j][b]){
            bool ok=false;
            for(auto [u,v]:dep[i][j][b])if(maybe[u][v][0]||maybe[u][v][1]){ok=true;break;}
            if(!ok){changed=true;maybe[i][j][b]=false;}
        }
    }
 }
 // For a union of complete chords, a subset is usable if the chosen
 // endpoints alternate. Recursively partition into usable tree pieces.
 void split(const vector<Edge>& V, Expect& D,int i,int j){
    Vec endpoints(bit(n),0);
    vector<unsigned char> alt(bit(n),0);
    for(int mask=1;mask<bit(n);mask++){
        int q=lo(mask);auto [x,y]=V[q];
        int e=endpoints[mask]=endpoints[mask&(mask-1)]|bit(x)|bit(y);
        int want=lo(e)&1;
        for(;e;e&=e-1){
            if((lo(e)&1)!=want)break;
            want^=1;
        }
        alt[mask]=!e;
    }
    vector<int> memo(bit(n),-2);
    memo[0]=0;
    auto solve=[&](auto&&self,int U)->bool{
        if(memo[U]!=-2)return memo[U]!=-1;
        int tail=U&(U-1);
        for(int S=tail;;S=(S-1)&tail){
            int Q=U^S;
            if(alt[Q]&&self(self,S)){
               memo[U]=Q;return true;
            }
            if(!S)break;
        }
        memo[U]=-1;
        return false;
    };
    int U=bit(n)-1;
    bool ok=solve(solve,U);
    assert(ok&&memo[U]!=U);
    for(;U;U^=memo[U]){
        int Q=memo[U];
        assert(!(Q&bit(i))||!(Q&bit(j)));
        int edges=0;
        for(int h=0;h<n;h++)if(Q&bit(h)){
            auto [a,b]=V[h];vector<Edge> order;
            for(int t=0;t<n;t++)if(Q&bit(t)){
                auto [x,y]=V[t];
                if((a<x&&x<b)!=(a<y&&y<b))order.emplace_back(a<x&&x<b?x:y,t);
            }
            edges+=order.size();
            sort(order.begin(),order.end());
            for(int r=2;r<int(order.size());r++){
                int x=order[r].second,y=order[r-2].second;
                if(x>y)swap(x,y);
                if(R[x]&bit(y))continue;
                if(cap==2&&(x==i||x==j||y==i||y==j))continue;
                D.emplace_back(x,y);
            }
        }
        assert(edges==2*(__builtin_popcount(Q)-1));
    }
 }
 bool admissible(int r){
    for(int j=1;j<r;j++)for(int i=0;i<j;i++)if(cls[i]==cls[j]){
        bool found=false;
        for(auto [x,y]:dep[i][j][ori[i]^ori[j]]){
            if(y<r){if(cls[x]!=cls[y])continue;}
            else{
                if(!maybe[x][y][0]&&!maybe[x][y][1])continue;
                if(x<r&&(sizes[cls[x]]==cap||(block[cls[x]]&R[y])))continue;
            }
            found=true;break;
        }
        if(!found)return false;
    }
    return true;
 }
 void fast(int i){
    if(dead)return;
    if(i==n){
        if(n-k>=2){total++;check();}
        return;
    }
    auto [a,b]=arcs[i];
    for(int j=0;j<=k;j++)if(sizes[j]<cap&&!(block[j]&R[i])){
        bool fresh=j==k;
        k+=fresh;sizes[j]++;block[j]|=bit(i);
        cls[i]=j;
        for(int o=0;o<2-fresh;o++){
            ori[i]=o;
            bool ok=true;
            for(int z=block[j]^bit(i);z;z&=z-1)if(!maybe[lo(z)][i][ori[lo(z)]^o]){ok=false;break;}
            if(!ok||!admissible(i+1))continue;
            types[a]=2*j+o;types[b]=2*j+1-o;
            fast(i+1);
        }
        block[j]^=bit(i);sizes[j]--;k-=fresh;
    }
 }
};
int main(int argc,char**argv){
 assert(argc>=4);
 int a=atoi(argv[1]),b=atoi(argv[2]),cap=atoi(argv[3]);
 set<Vec> T={{1,0}};
 for(int n=2;n<=b;n++){
    T=extend(T);
    if(n<a)continue;
    long long cnt=0,holes=0,fail=0;
    int trees=0;
    for(auto& X:T){
        Filter I(X,cap,0,10000000,1);
        I.fast(0);
        cnt+=I.tried;holes+=I.holes;fail+=I.fail;
        if(I.dead)break;
        if(++trees%500==0)cerr<<"progress "<<n<<" "<<trees<<" "<<cnt<<endl;
    }
    cerr<<"n "<<n<<" trees "<<T.size()<<" after filter "<<cnt<<" holes "<<holes<<" zero "<<fail<<endl;
    if(fail)break;
 }
}
