#define ULTRA_FAST
// Assumes the question for all strictly smaller sizes (with the same cap).
// Decouple geometry of the first change from class assignments.
// For every same-class pair one irreducible partition after changing
// the pairing must contain at least one new same-class exception.
#define main slow_main
#include "ultra_check_42_search.cpp"
#undef main
#include <cassert>
vector<unsigned char> altIndex;
void buildAlternators(int n,int start,int last,int mask){
    if((last-start)&1)altIndex[mask]=1;
    for(int i=last+1;i<2*n;i+=2)buildAlternators(n,start,i,mask|bit(i));
}
struct Filter:Instance{
 Vec masks;
 int positions[MX]={};
 bool findCover(int residual){
    if(!residual)return true;
    int firstType=types[lo(residual)];
    int firstVertex=residual&-residual;
    for(int j=positions[firstType^1]&residual;j;j&=j-1)
       if(tryGroup(residual,firstVertex|(j&-j),0,firstType/2))return true;
    return false;
 }
 bool tryGroup(int residual,int sub,int a,int ban){
    if(altIndex[sub]&&findCover(sub^residual))return true;
    for(int j=a;j<k;j++)if(j!=ban){
        for(int x=positions[2*j]&residual;x;x&=x-1)
            for(int y=positions[2*j+1]&residual;y;y&=y-1)
                if(tryGroup(residual,sub|(x&-x)|(y&-y),j+1,ban))return true;
    }
    return false;
 }
 void certify(){
    tried++;
    fill(positions,positions+MX,0);
    for(int i=0;i<2*n;i++) positions[types[i]]|=bit(i);
    if(findCover(all))return;
    if(alts.empty())for(int s=0;s<2*n;s++)extendAlt(bit(s),s,s);
    tried--;
    long long old=holes;
    check();
    assert(holes>old);
 }

 using Expect=vector<Edge>;
 Expect dep[MX][MX][2];
 bool maybe[MX][MX][2]={};
 int cls[MX]={},ori[MX]={},leaves=0; Expect guards[MX];
 long long total=0;
 Filter(const Vec& X,int bound,int dist,int show0,int stop0):Instance(X,bound,dist,show0,stop0){
    masks.resize(bit(n));
    for(int r=1;r<bit(n);r++){
        auto [x,y]=arcs[lo(r)];
        masks[r]=masks[r&(r-1)]|bit(x)|bit(y);
    }
    for(int i=0;i<n;i++){
       int near=0;
       for(int j=0;j<n;j++)if(d[i][j]==1)near|=bit(j);
       if(__builtin_popcount(near)!=1)continue;
       int span=arcs[i].second-arcs[i].first;
       if(span!=2&&span!=2*n-2)continue;
       leaves|=bit(i);
       int h=lo(near);
       auto [a,b]=arcs[h];vector<Edge> order;
       for(int j=0;j<n;j++)if(d[h][j]==1){
           auto [x,y]=arcs[j];
           order.emplace_back(a<x&&x<b?x:y,j);
       }
       sort(order.begin(),order.end());
       for(int j=3;j<int(order.size());j++)if(order[j-1].second==i||order[j-2].second==i)
           guards[i].emplace_back(order[j-3].second,order[j].second);
    }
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
    int xi=masks[bit(i)]^bit(V[i].first)^bit(V[i].second);
    auto alt=[&](int Q){
        if((Q&bit(i))&&(Q&bit(j)))return false;
        return bool(altIndex[masks[Q]^((Q&(bit(i)|bit(j)))?xi:0)]);
    };
    vector<int> memo(bit(n),-2);
    memo[0]=0;
    auto solve=[&](auto&&self,int U)->bool{
        if(memo[U]!=-2)return memo[U]!=-1;
        int tail=U&(U-1);
        for(int S=tail;;S=(S-1)&tail){
            int Q=U^S;
            if(alt(Q)&&self(self,S)){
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
    for(int w=leaves&(bit(r)-1);w;w&=w-1){
        int i=lo(w);
        if(sizes[cls[i]]!=1)continue;
        bool block=false;
        for(auto [u,v]:guards[i])if(u>=r||v>=r||cls[u]==cls[v]){block=true;break;}
        for(int j=r;j<n&&!block;j++)if(maybe[i][j][0]||maybe[i][j][1])block=true;
        if(!block)return false;
    }
    return true;
 }
 void fast(int i){
    if(dead)return;
    if(i==n){
        if(n-k>=2){total++;certify();}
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
#ifndef ULTRA_NO_FAST_MAIN
int main(int argc,char**argv){
 assert(argc>=4);
 int a=atoi(argv[1]),b=atoi(argv[2]),cap=atoi(argv[3]);
 set<Vec> T={{1,0}};
 for(int n=2;n<=b;n++){
    T=extend(T);
    if(n<a)continue;
    altIndex.assign(bit(2*n),0);
    for(int s=0;s<2*n;s++)buildAlternators(n,s,s,bit(s));
    long long cnt=0,holes=0,fail=0;
    int trees=0;
    for(auto& X:T){
        Filter I(X,cap,0,10000000,1);
        I.fast(0);
        cnt+=I.tried;holes+=I.holes;fail+=I.fail;
        if(I.dead)break;
        if(++trees%5000==0)cerr<<"progress "<<n<<" "<<trees<<" "<<cnt<<endl;
    }
    cerr<<"n "<<n<<" trees "<<T.size()<<" after filter "<<cnt<<" holes "<<holes<<" zero "<<fail<<endl;
    if(fail)break;
 }
}

#endif
