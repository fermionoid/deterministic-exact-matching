// Complete search for perturbations of the step-two order supported in
// one interval of L original labels. Original A is 0,1,...,D-1.
// p[x] is the label in the second cycle at original step-two slot x.
#include <array>
#include <algorithm>
#include <cassert>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using U=unsigned;
int zero(int s){return ((s^4)&4)|((s&1)<<1)|(((s>>1)&1)^1);}
int one(int s){return (s&6)?-1:((s&1)<<1);}
U R[64][8][8];
int A[4096][2],B[4096][4];
int main(int argc,char**argv){
    int L=argc>1?atoi(argv[1]):10;
    assert(L>0&&L<=11);
    int T=1<<L;
    vector<pair<int,int>> cases;
    for(int k=3;k<=L+2;k+=2)
        for(int d:{-2,0}){
            int n=3*k+d;
            while(n<L)n+=4;
            cases.emplace_back(n,k);
        }
    for(int x=0;x<8;++x){
        R[0][x][x]=1;
        assert(zero(zero(zero(zero(x))))==x);
        for(int i=0;i<60;++i)for(int y=0;y<8;++y){
            R[i+1][x][zero(y)]|=R[i][x][y];
            int t=one(y);
            if(t>=0)R[i+1][x][t]|=R[i][x][y]<<1;
        }
    }
    for(int mask=0;mask<T;++mask){
        for(int s=0;s<2;++s){
            int x=s;
            for(int i=0;i<L;++i){
                if(mask>>i&1){if(x){x=-1;break;}}
                else x^=1;
            }
            A[mask][s]=x;
        }
        for(int s=0;s<4;++s){
            int x=s;
            for(int i=0;i<L;++i){
                if(mask>>i&1){if(x&2){x=-1;break;}}
                else x^=2;
                x=((x&1)<<1)|(x>>1);
            }
            B[mask][s]=x;
        }
    }
    vector<U> pairs(T*T);
    vector<pair<int,int>> order;
    for(int b=0;b<T;++b){
        int t=__builtin_popcount(b),gain=0;
        for(int a=0;a<T;++a)if(__builtin_popcount(a)==t){
            U attainable=0;
            for(int s=0;s<8;++s){
                int x=A[a][s>>2],y=B[b][s&3];
                if(x<0||y<0)continue;
                int z=x*4+y;
                for(int j=0;j<(int)cases.size();++j){
                    auto [n,k]=cases[j];
                    if(k>=t&& (R[n-L][z][s]>>(k-t)&1))attainable|=1u<<j;
                }
            }
            pairs[b*T+a]=attainable;
            gain+=__builtin_popcount(attainable);
        }
        if(gain)order.emplace_back(-gain,b);
    }
    sort(order.begin(),order.end());
    vector<int> perm(L);iota(perm.begin(),perm.end(),0);
    long long count=0;
    U full=(1u<<cases.size())-1;
    int split=L/2;
    vector<int> low(1<<split),high(1<<(L-split));
    do{
        U hits=0;
        for(int i=0;i<split;++i)
            for(int j=0;j<1<<i;++j)low[(1<<i)+j]=low[j]|(1<<perm[i]);
        for(int i=0;i<L-split;++i)
            for(int j=0;j<1<<i;++j)high[(1<<i)+j]=high[j]|(1<<perm[split+i]);
        for(auto [score,b]:order){
            int a=low[b&((1<<split)-1)]|high[b>>split];
            hits|=pairs[b*T+a];
            if(hits==full)break;
        }
        if(hits!=full){
            for(int j=0;j<(int)cases.size();++j)if(!(hits>>j&1))
                cout<<"NO "<<cases[j].first<<" "<<cases[j].second<<endl;
            for(int i:perm)cout<<i<<" ";
            cout<<endl;return 1;
        }
        ++count;
    }while(next_permutation(perm.begin(),perm.end()));
    cout<<"width "<<L<<" trials "<<count<<" all passed";
    for(auto [n,k]:cases)cout<<" ("<<n<<","<<k<<")";
    cout<<endl;
}

