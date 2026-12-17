// Alternating Hamiltonian cycle plus free chords. Incremental parity and intersection tests.
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
#include <algorithm>
#include <numeric>
#include <cstring>
using namespace std;
using U=unsigned long long;
constexpr int N=60;
U B(int i){return 1ULL<<i;}
int first(U x){return __builtin_ctzll(x);}
int pc(U x){return __builtin_popcountll(x);}
int n,goal,mode;
U ALL;
int y[N],x[N],to[2*N];
vector<int> a[2*N];
vector<U> alt;
struct Basis {
    U piv[N]{};
    bool add(U used,U edge){
        U w=edge<<1|((used&1)^1);
        while(w>1){
            int i=63-__builtin_clzll(w);
            if(!piv[i]){piv[i]=w;return true;}
            w^=piv[i];
        }
        return w==0;
    }
    U solution(){
        U sel=1;
        for(int j=1;j<N;j++)if(__builtin_parityll(piv[j]&sel))sel|=B(j);
        return sel>>1;
    }
};
struct State{
    Basis base;
    U pairs[N];
    int score(){
        int t=0;
        for(int i=0;i<n;i++)t+=pc(pairs[i]);
        return t;
    }
    bool put(U support,U edges,int last){
        if(pc(support)<3)return false;
        for(int i=0;i<last;i++)if(!(alt[i]&support))return false;
        if(!base.add(support,edges))return false;
        alt.push_back(support);
        for(U b=ALL^support;b;b&=b-1)pairs[first(b)]&=support;
        return true;
    }
    bool extend(int head,int exit,int last,U support,U edges){
        for(int j:a[exit]){
            int next=j<0?to[exit]:x[j]^y[j]^exit;
            U z=j<0?edges:edges|B(j);
            if(next==head){
                if(!put(support,z,last))return false;
            }else if(!(support&B(next/2))){
                if(!extend(head,next^1,last,support|B(next/2),z))return false;
            }
        }
        return true;
    }
};
mt19937_64 gen(81257342);
long long runs;
struct Edge{int u,v;};
int best;
void record(int k,State& st){
    int w=st.score();
    if(w<best){
        best=w;
        printf("mode=%d n=%d remain=%d k=%d alt=%zu run=%lld parity=%llu\n",mode,n,w,k,alt.size(),runs,st.base.solution());
        for(int j=0;j<k;j++)printf("(%d,%d),",x[j],y[j]);
        puts("");fflush(stdout);
        if(!w)exit(0);
    }
}
void run(){
    State st{};
    for(int i=0;i<n;i++)st.pairs[i]=ALL^B(i);
    alt.clear();if(mode<4)alt.push_back(ALL);
    for(int i=0;i<2*n;i++){
        to[i]=i%2?(i+1)%(2*n):(i-1+2*n)%(2*n);
        a[i].clear();if(mode<4)a[i].push_back(-1);
    }
    int len=0;
    vector<Edge> pool;
    for(int i=0;i<2*n;i++)for(int j=i+1;j<2*n;j++){
        if(i/2==j/2||(mode<4&&to[i]==j))continue;
        if(mode<4&&((i^j)&1)){
            int p=i%2?j:i,q=i^j^p;
            if(((q/2-p/2+n)%n)+1<3)continue;
        }
        pool.push_back({i,j});
    }
    shuffle(pool.begin(),pool.end(),gen);
    bool greedy=gen()%2;
    int maxdeg=mode==1||mode==4?1:mode==2||mode==5?2:20;
    while(!pool.empty()&&len<min(55,(mode==1?n-1:(mode>=4?3:2)*n))){
        long long high=-1;int selected=-1,attempts=0;
        vector<Edge> keep;
        for(int h=0;h<int(pool.size());h++){
            auto e=pool[h];
            if(int(a[e.u].size())>maxdeg||int(a[e.v].size())>maxdeg)continue;
            if(mode==1){
                int q=to[e.u];
                while(a[q].size()>1){
                    int k=a[q][1];q=to[q^x[k]^y[k]];
                }
                if(q==e.v)continue;
            }
            if(attempts>goal){keep.push_back(e);continue;}
            State test=st;
            int here=alt.size();
            bool ok=test.extend(e.u^1,e.v^1,here,B(e.u/2)|B(e.v/2),B(len));
            int change=alt.size()-here;
            alt.resize(here);
            if(!ok)continue;
            int gain=st.score()-test.score();
            long long score=(greedy?gain*7:gain*2)+(gen()%100);
            if(change==0)score=gen()%65;
            keep.push_back(e);
            if(score>high){high=score;selected=keep.size()-1;}
            attempts++;
        }
        if(selected<0)break;
        auto e=keep[selected];
        keep.erase(keep.begin()+selected);
        pool.swap(keep);
        if(!st.extend(e.u^1,e.v^1,alt.size(),B(e.u/2)|B(e.v/2),B(len)))abort();
        x[len]=e.u;y[len]=e.v;
        a[e.u].push_back(len);a[e.v].push_back(len);
        len++;
        if(mode!=1||len==n-1)record(len,st);
    }
}
int main(int argc,char**argv){
    mode=argc>1?atoi(argv[1]):1;
    int times=argc>2?atoi(argv[2]):5000;
    goal=argc>3?atoi(argv[3]):8;
    int limit=argc>4?atoi(argv[4]):16;
    if(limit>N||times<0||goal<0||mode<1||mode>5)return 1;
    for(n=(mode>=4?5:10);n<=limit;n++){
        ALL=B(n)-1;best=8;
        for(runs=0;runs<times;runs++)run();
        printf("done %d best bound %d\n",n,best);fflush(stdout);
    }
    return 0;
}
