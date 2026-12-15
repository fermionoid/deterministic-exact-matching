// Compressed single-contact systems, no three paths share a matched edge.
// Each pair of ordered routes has four states: parallel or three U-turn phases.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;
using Key=__uint128_t;
struct Hash {size_t operator()(Key v) const{return (U)v ^ (U)(v>>64)*0x9e3779b97f4a7c15ULL;}};
struct Edge{int t,w;};
struct State{
    int n;
    int ord[8][8],type[8][8];
    Key key(int skip=-1)const{
        Key ans=0;
        for(int i=0;i<n;i++)if(i!=skip){
            int rank=0,jj=0,k=n-1-(skip!=-1);
            for(int j=0;j<n-1;j++){
                int v=ord[i][j];
                if(v==skip)continue;
                int a=0;
                for(int u=j+1;u<n-1;u++)a+=ord[i][u]!=skip&&ord[i][u]<v;
                rank=rank*(k-jj++)+a;
            }
            ans=(ans<<10)|rank;
            for(int j=i+1;j<n;j++)if(j!=skip)ans=(ans<<2)|type[i][j];
        }
        return ans;
    }
};
unordered_set<Key,Hash> good[9];
vector<State> all[9];
long long tests[9],cand[9];
#ifdef DOUBLED
constexpr int limit=7;
#else
constexpr int limit=4;
#endif
int d[64];Edge adj[64][4];
U bit(int x){return U(1)<<x;}
void edge(int u,int v,int w){
    assert(d[u]<4&&d[v]<4&&u!=v);
    adj[u][d[u]++]={v,(w+12)%3};
    adj[v][d[v]++]={u,(w+12)%3};
}
// Return true if a complete matching with one of the forbidden labels exists.
bool fail(U mask,int phase,int bad){
    if(!mask)return bad>>phase&1;
    int v=__builtin_ctzll(mask);
    mask^=bit(v);
    for(int i=0;i<d[v];i++){
        auto e=adj[v][i];
        if((mask>>e.t&1)&&fail(mask^bit(e.t),(phase+e.w)%3,bad))return true;
    }
    return false;
}
int setup(const State&s){
    int n=s.n,h=n*(n-1);

    fill(d,d+h+2*n,0);
    int id[8][8],l=0;
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
        id[i][j]=id[j][i]=l;edge(l,l+1,0);l+=2;
    }
    for(int i=0;i<n;i++){
        int v=h+2*i,L=0;
        edge(v,v+1,0); // M outside
        for(int k=0;k<n-1;k++){
            int j=s.ord[i][k],kind=s.type[i][j];
            int u=id[i][j]+(i>j&&kind);
            int next=i<j?0:(kind?kind-1:1);
            edge(v,u,next-L);
            v=u^1;L=next;
        }
        edge(v,h+2*i+1,1-L);
    }
    return h;
}
bool check(const State&s){
    int n=s.n,h=setup(s);
    ++tests[n];
    U U0=bit(h)-1;
    if(fail(U0,0,6))return false;
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)
        if(fail(U0|bit(h+2*i)|bit(h+2*j+1),0,6))return false;
#ifdef DOUBLED
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)
        if(fail(U0|bit(h+2*i)|bit(h+2*j),0,6))return false;
#endif
    return !fail(bit(h+2*n)-1,0,4);
}
void accept(const State &s){
    ++cand[s.n];
    if(!check(s))return;
    bool ok=good[s.n].insert(s.key()).second;
    assert(ok);all[s.n].push_back(s);
}
void insertions(State&cur,const State&prev,int i){
    int c=prev.n;
    if(i==c){
        ++cand[c+1];
        // The old system is good. Test other induced suborders.
        for(int j=0;j<c;j++)if(!good[c].count(cur.key(j)))return;
        --cand[c+1];
        accept(cur);return;
    }
    for(int j=0;j<=c-1;j++){
        for(int a=0;a<c;a++)cur.ord[i][a]=a==j?c:prev.ord[i][a-(a>j)];
        for(int t=0;t<4;t++){
#ifdef DOUBLED
            if(t>=2)break;
#endif
            cur.type[i][c]=cur.type[c][i]=t;
            // For each triple ending in c, the induced order must be viable.
            bool ok=true;
            if(c>=3) for(int p=0;p<i;p++){
                State q={};q.n=3;int ids[3]={p,i,c};
                for(int u=0;u<3;u++){
                    int a=0;
                    for(int b=0;b<c;b++)for(int v=0;v<3;v++)
                        if(cur.ord[ids[u]][b]==ids[v])q.ord[u][a++]=v;
                    assert(a==2);
                    for(int v=0;v<3;v++)q.type[u][v]=cur.type[ids[u]][ids[v]];
                }
                if(!good[3].count(q.key())){ok=false;break;}
            }
            if(ok)insertions(cur,prev,i+1);
        }
    }
}
int main(){
    State base={};base.n=1;all[1].push_back(base);good[1].insert(base.key());
    for(int n=2;n<=limit;n++){
        for(auto &s:all[n-1]){
            State w=s;w.n=n;
            for(int j=0;j<n-1;j++)w.ord[n-1][j]=j;
            do{insertions(w,s,0);}while(next_permutation(w.ord[n-1],w.ord[n-1]+n-1));
        }
        cout<<"n="<<n<<" generated="<<cand[n]<<" checked="<<tests[n]<<" pass="<<all[n].size()<<endl;
        if(all[n].empty())break;
        int best=0,bc=0;
        auto s=all[n].front();
        for(auto &q:all[n]){
            int h=setup(q);
            U U0=bit(h)-1;
            int cnt=0;
            bool hom=true;
            for(int i=0;i<n;i++){
                bool ok=true;
                for(int j=0;j<n;j++)if(i!=j){
                    if(fail(U0|bit(h+2*i)|bit(h+2*j),0,6))ok=false;
                    hom&=q.type[i][j]==q.type[0][1];
                }
                cnt+=ok;
            }
            if(hom)bc++;
            if(cnt>best){best=cnt;s=q;}
        }
        cout<<"uniform_pair_type="<<bc<<" left_copyable="<<best<<endl;
        for(int i=0;i<n;i++){
            for(int j=0;j<n-1;j++)cout<<s.ord[i][j];
            cout<<' ';
        }
        cout<<" / ";
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)cout<<s.type[i][j];
        cout<<endl;
    }
}
