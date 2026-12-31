// All simple bipartite graphs of order <=5+5, with a distinguished PM.
// Relabel that PM to the identity. An arc i->j is the edge L_i R_j.
// Work only on strongly connected supports (one matching-covered component).
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using U=uint32_t;
using S=__uint128_t;
int n,m,k,id[6][6],a[24],b[24];
U graph;
struct Cycle{U mask,vertices;};
vector<Cycle> avail,cycles;
void gen(int start,int u,U used,U arcs){
    if(u!=start)avail.push_back({arcs|(1u<<id[u][start]),used});
    for(int i=start+1;i<n;i++)if(!(used>>i&1))
        gen(start,i,used|(1u<<i),arcs|(1u<<id[u][i]));
}
bool strong(){
    for(int d=0;d<2;d++){
        int seen=1;
        for(int i=1;i<n;i++)for(U x=graph;x;x&=x-1){
            int j=__builtin_ctz(x),s=a[j],t=b[j];
            if(d)swap(s,t);
            if(seen>>s&1)seen|=1<<t;
        }
        if(seen+1!=(1<<n))return false;
    }
    return true;
}
long long connected,orbits,hist[6],classed,extra,orbsplit;
set<S> signs;
int leftg[6],rightg[6];
// U_0,U_1,U_2 are 0..2. V_0,V_1,V_2 are 3..5.
// The three crossing edges of the given PM identify a simultaneous indexing.
void trygroups(int i,int used){
    if(n-i<3-used)return;
    if(i<n){
        if(used<3){
            leftg[i]=used;rightg[i]=used+3;
            trygroups(i+1,used+1);
        }
        if(n-i>3-used)for(int c=0;c<6;c++){
            leftg[i]=rightg[i]=c;
            trygroups(i+1,used);
        }
        return;
    }
    int cats=0;
    for(int j=0;j<n;j++)if(leftg[j]!=rightg[j])cats|=1<<(4*leftg[j]);
    for(U x=graph;x;x&=x-1){
        int j=__builtin_ctz(x),l=leftg[a[j]],r=rightg[b[j]];
        if(l==r)continue;
        if(l>2||r<3)return;
        cats|=1<<(3*l+r-3);
    }
    if(cats!=511)return;
    S sig=0;
    for(int z=0;z<k;z++){
        int p[3]={0,1,2};
        for(U x=cycles[z].mask;x;x&=x-1){
            int j=__builtin_ctz(x),l=leftg[a[j]],r=rightg[b[j]];
            if(l!=r)p[l]=r-3;
        }
        assert(p[0]!=p[1]&&p[0]!=p[2]&&p[1]!=p[2]);
        if(((p[0]>p[1])+(p[0]>p[2])+(p[1]>p[2]))&1)sig|=S(1)<<z;
    }
    signs.insert(sig);
}
// Echelon equations over F3, with two bit masks for the residues 1 and 2.
struct Row{U l,r;};
Row bas[24];
Row sub(Row a,Row b){
    U x=a.l|a.r,y=b.l|b.r;
    return {(a.l&~y)|(b.r&~x)|(a.r&b.l),(a.r&~y)|(b.l&~x)|(a.l&b.r)};
}
void solve(int i,S sig,U bad){
    if(i==k){
        int tau=n;
        for(U h=0;h<(1u<<n);h++){
            if(__builtin_popcount(h)>=tau)continue;
            bool covers=true;
            for(U x=bad;x;x&=x-1)if(!(h&__builtin_ctz(x))){covers=false;break;}
            if(covers)tau=__builtin_popcount(h);
        }
        ++hist[tau];
        if(tau>2){cerr<<"pin failed "<<n<<" "<<graph<<endl;abort();}
        if(tau==2){
            ++classed;
            if(!signs.count(sig)){cerr<<"no split "<<n<<" "<<graph<<endl;abort();}
        }else if(signs.count(sig))++extra;
        return;
    }
    auto [arcs,h]=cycles[i];
    Row row={arcs,0};
    U one=1u<<m;
    int j;
    while((row.l|row.r)&(one-1)){
        j=__builtin_ctz(row.l|row.r);
        if(!bas[j].l)break;
        Row b=bas[j];
        if(row.r>>j&1)swap(b.l,b.r);
        row=sub(row,b);
    }
    bool freevar=(row.l|row.r)&(one-1);
    bool flip=freevar&&(row.r>>j&1);
    if(flip)swap(row.l,row.r);
    if(freevar||!(row.l|row.r)){
        if(freevar)bas[j]=row;
        solve(i+1,sig,bad);
        if(freevar)bas[j]={};
    }
    if(freevar||row.l==one){
        // The value of the reduced row equals the original cycle sum.
        // If we changed its sign, store the corresponding RHS with that sign.
        for(U x=bad;x;x&=x-1)if(!(h&__builtin_ctz(x)))return;
        if(freevar){
            bas[j]=sub(row,flip?Row{0,one}:Row{one,0});
        }
        solve(i+1,sig|(S(1)<<i),bad|(1u<<h));
        if(freevar)bas[j]={};
    }
}
int main(){
    for(n=1;n<=5;n++){
        connected=orbits=classed=extra=orbsplit=0;fill(hist,hist+6,0);
        m=0;
        for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j){id[i][j]=m;a[m]=i;b[m++]=j;}
        avail.clear();
        for(int i=0;i<n;i++)gen(i,i,1u<<i,0);
        assert(avail.size()<128);
        sort(avail.begin(),avail.end(),[](Cycle a,Cycle b){return __builtin_popcount(a.mask)<__builtin_popcount(b.mask);});
        vector<bool> done(1u<<m);
        for(graph=0;graph<1u<<m;graph++){
            if(done[graph])continue;
            int p[5]={0,1,2,3,4};
            do{
                U y=0;
                for(U x=graph;x;x&=x-1){
                    int j=__builtin_ctz(x);
                    y|=1u<<id[p[a[j]]][p[b[j]]];
                }
                done[y]=true;
            }while(next_permutation(p,p+n));
            ++orbits;
            if(!strong())continue;
            ++connected;
            cycles.clear();for(auto c:avail)if(!(c.mask&~graph))cycles.push_back(c);
            k=cycles.size();
            signs.clear();trygroups(0,0);orbsplit+=signs.size();
            solve(0,0,0);
        }
        cout<<n<<" orbits="<<orbits<<" strong="<<connected<<" pinned="<<hist[0]<<","<<hist[1]<<","<<hist[2]
            <<" split_signatures="<<orbsplit<<" verified="<<classed<<" extra="<<extra<<endl;
        assert(!extra&&classed==orbsplit&&hist[0]==connected);
    }
}
