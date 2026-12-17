// Exhaustive rooted enumeration, unrelated to the ordering in path.cpp.
// M=(2i,2i+1), J=(2i+1,2i+2) modulo 2n. J and M form one Hamilton cycle.
// A path starts at 0 (the unique relabeling). Append unused J blocks in either direction.
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <algorithm>
#include <vector>
using namespace std;
using W=uint32_t;
const int N=24;
inline W bit(int i){return W(1)<<i;}
int n,J[2*N],ch[2*N],code[2*N],path[2*N];
W all;
vector<W> H;
long long branches,leaves,attempts;
int smallest;
struct State{
    W basis[N],pairs[N];
    bool include(W C,W mask,int old){
        if(__builtin_popcount(C)<3)return false;
        for(int i=0;i<old;i++)if(!(C&H[i]))return false;
        W a=(mask<<1)|((C&1)^1);
        while(a>1){
            int t=31-__builtin_clz(a);
            if(!basis[t]){basis[t]=a;break;}
            a^=basis[t];
        }
        if(a==1)return false;
        for(W s=all^C;s;s&=s-1)pairs[__builtin_ctz(s)]&=C;
        H.push_back(C);
        return true;
    }
    bool dfs(int u,int goal,W C,W mask,int old){
        for(int c=0;c<2;c++){
            int v=(c?ch[u]:J[u]);
            if(v<0)continue;
            W q=c?mask|code[u]:mask;
            if(v==goal){
                if(!include(C,q,old))return false;
            } else if(!(C&bit(v/2))){
                if(!dfs(v^1,goal,C|bit(v/2),q,old))return false;
            }
        }
        return true;
    }
};
void enumerate(int k,W remaining,const State &parent){
    if(!remaining){
        ++leaves;
        int cnt=0;
        for(int i=0;i<n;i++)cnt+=__builtin_popcount(parent.pairs[i]);
        cnt/=2;
        smallest=min(smallest,cnt);
        if(!cnt){
            printf("Potential counterexample n=%d\n",n);
            for(int i=0;i<2*n;i++)printf("%d ",path[i]);
            puts("");fflush(stdout);
            exit(0);
        }
        return;
    }
    ++branches;
    int u=path[2*k-1];
    for(W z=remaining;z;z&=z-1){
        int v=__builtin_ctz(z);
        if(v/2==u/2)continue;
        ++attempts;
        int old=H.size();
        State st=parent;
        if(st.dfs(v^1,u^1,bit(u/2)|bit(v/2),bit(k-1),old)){
            ch[u]=v;ch[v]=u;code[u]=code[v]=bit(k-1);
            path[2*k]=v;path[2*k+1]=J[v];
            enumerate(k+1,remaining^bit(v)^bit(J[v]),st);
            ch[u]=ch[v]=-1;
        }
        H.resize(old);
    }
}
int main(int argc,char**argv){
    for(n=argc>1?atoi(argv[1]):3;n<=(argc>2?atoi(argv[2]):11);n++){
        if(n>15||n<3)return 1;
        all=bit(n)-1;
        State st{};
        for(int i=0;i<2*n;i++){J[i]=(i%2?(i+1)%(2*n):(i+2*n-1)%(2*n));ch[i]=-1;}
        for(int i=0;i<n;i++)st.pairs[i]=all^bit(i);
        path[0]=0;path[1]=J[0];
        H.clear();H.push_back(all);
        smallest=n*n;attempts=branches=leaves=0;
        enumerate(1,(bit(2*n)-1)^bit(0)^bit(J[0]),st);
        printf("n=%d prefix=%lld attempts=%lld leaves=%lld min=%d\n",n,branches,attempts,leaves,smallest);fflush(stdout);
    }
    return 0;
}
