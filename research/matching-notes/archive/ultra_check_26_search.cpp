#include <algorithm>
#include <array>
#include <vector>
#include <random>
#include <iostream>
#include <cstdlib>
#include <cmath>
#include <cstdint>
#include <cstring>
using namespace std;
using W=uint64_t;
using V=uint32_t;
int n,k;
mt19937_64 gen;
int rnd(int x){return gen()%x;}
const W rhs=1ull<<63;
struct Cand {
    vector<int> es;
    int lost=1000,pm=0,bad=0,alive=0;
    W used=0;
    double fit=1e10;
};
struct Test {
    V adj[32],cover[16];
    W marks[32][32],piv[64],used;
    int pm,bad;
    void init(int m) {
        memset(adj,0,sizeof(adj));
        for(int i=0;i<2*n;i++) {adj[i]=1u<<(i^1);marks[i][i^1]=0;}
    }
    void put(int a,int b,int j) {
        adj[a]|=1u<<b;adj[b]|=1u<<a;
        marks[a][b]=marks[b][a]=1ull<<j;
    }
    bool rec(V rem,W off,V fixed) {
        if(rem==0){
            int d=n-__builtin_popcount(fixed);
            if((fixed & ((1u<<k)-1))==((1u<<k)-1)){pm++;return true;}
            if(d<=2)return false;
            W q=off|rhs;
            while(q&&q!=rhs){
                int z=__builtin_ctzll(q);
                if(!piv[z]){piv[z]=q;break;}
                q^=piv[z];
            }
            if(q==rhs)return false;
            for(V t=fixed;t;t&=t-1)cover[__builtin_ctz(t)]|=fixed;
            used|=off;bad++;return true;
        }
        int a=__builtin_ctz(rem);
        rem^=1u<<a;
        for(V t=adj[a]&rem;t;t&=t-1){
            int b=__builtin_ctz(t);
            if(!rec(rem^(1u<<b),off|marks[a][b],fixed|((a^b)==1?1u<<(a/2):0u)))return false;
        }
        return true;
    }
    bool eval(Cand& c){
        memset(piv,0,sizeof(piv));memset(cover,0,sizeof(cover));pm=bad=0;used=0;
        if(!rec((1u<<(2*n))-1,0,0))return false;
        int l=0,parts=0,f=0;
        for(int i=0;i<n;i++){
            V t=(((1u<<n)-1) & (~0u<<(i+1)))&~cover[i];
            int add=__builtin_popcount(t);
            l+=add;
            parts+=__builtin_popcount(t & ((1u<<k)-1));
            if(!cover[i])f++;
        }
        c.lost=l;c.pm=pm;c.bad=bad;c.used=used;c.alive=__builtin_popcountll(used);
        c.fit=l+1.05*parts+f*2-.13*log(pm)-.1*log(1+bad)-.016*c.alive;
        return true;
    }
    Cand fill(vector<int> es,int mx){
        Cand c;init(0);eval(c);
        V block[32]={};
        for(int x:es){
            int a=x/32,b=x%32,j=c.es.size();
            if(block[a]&(1u<<b))continue;
            if(a/2<k&&(adj[a^1]&(1u<<(b^1))))continue;
            block[a]|=1u<<b;
            put(a,b,j);
            if(!eval(c)){
                adj[a]^=1u<<b;adj[b]^=1u<<a;
            }else{
                c.es.push_back(x);
                if(c.lost==0||j+1>=mx)break;
            }
        }
        return c;
    }
} test;
void show(const Cand &c){
    cout<<"n k lost pm bad active edges "<<n<<" "<<k<<" "<<c.lost<<" "<<c.pm<<" "<<c.bad<<" "<<c.alive<<" "<<c.es.size()<<endl;
    for(int x:c.es)cout<<"("<<x/32<<","<<x%32<<"),";cout<<endl;
}
int main(int argc,char**argv){
    n=atoi(argv[1]);k=atoi(argv[2]);gen.seed(atoi(argv[3]));
    int rounds=atoi(argv[4]),mx=min(62,4*n+6);
    vector<int> all;
    for(int i=0;i<2*n;i++)for(int j=i+1;j<2*n;j++)if(j!=(i^1))all.push_back(i*32+j);
    int best=1e6;
    for(int rr=0;rr<rounds;rr++){
        vector<Cand> pool;
        for(int it=0;it<150;it++){
            shuffle(all.begin(),all.end(),gen);vector<int> es;
            if(it>=8&&rnd(20)){
                int pos=rnd(pool.size());
                pos=min(pos,rnd(pool.size()));
                const auto& pa=pool[pos];
                int keep=45+rnd(48);
                for(int i=0;i<pa.es.size();i++)if(rnd(100)<keep && ((pa.used>>i&1)||rnd(100)<60))
                    es.push_back(pa.es[i]);
                shuffle(es.begin(),es.end(),gen);
            }
            es.insert(es.end(),all.begin(),all.end());
            Cand c=test.fill(es,mx);
            if(c.lost<best){show(c);best=c.lost;}
            if(!c.lost){if(best==0)show(c);return 0;}
            c.fit+=rnd(100)*.003;
            pool.push_back(c);
            sort(pool.begin(),pool.end(),[](const Cand&a,const Cand&b){return a.fit<b.fit;});
            if(pool.size()>12)pool.pop_back();
        }
    }
}
