// Exhaust all counterexample cores for m <= 7 matched pairs.
// A word encodes the 4*C(m,2) edges outside the reference matching.
#include <algorithm>
#include <array>
#include <vector>
#include <iostream>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <set>
using namespace std;
using W=__uint128_t;
int firstbit(W x){return uint64_t(x)?__builtin_ctzll(uint64_t(x)):64+__builtin_ctzll(uint64_t(x>>64));}
int wt(W x){return __builtin_popcountll(uint64_t(x))+__builtin_popcountll(uint64_t(x>>64));}
const W RHS=W(1)<<127;
int m,k,g;
long long countA=0;
W mark[14][14];
int lo[84],hi[84],adj[14];
int cover[7];
W piv[128];
long long visited,valid,limit;
struct Cycle{int supp;W bits;};
vector<Cycle> cycles;
vector<W> opts[21];
int X[21],Y[21],P;
void listcycles(int first,int last,int supp,W bits){
    if(__builtin_popcount(supp)>=3 && ((1<<k)-1)&supp){
        W b=bits | mark[last][first];
        if(__builtin_ctz(supp)==first/2)
            cycles.push_back({supp,b});
    }
    for(int a=first+2;a<2*m;a++)if(!(supp&(1<<(a/2))))
        listcycles(first,a^1,supp|(1<<(a/2)),bits|mark[last][a]);
}
bool checkpm(int rem,int fixed,W used){
    if(!rem){
        if((fixed&((1<<k)-1))==((1<<k)-1))return true;
        if(m-__builtin_popcount(fixed)<g)return false;
        W q=used|RHS;
        while(q&&q!=RHS){
            int a=firstbit(q);
            if(!piv[a]){piv[a]=q;break;}
            q^=piv[a];
        }
        if(q==RHS)return false;
        for(int t=fixed;t;t&=t-1)cover[__builtin_ctz(t)]|=fixed;
        return true;
    }
    int a=__builtin_ctz(rem);
    rem^=1<<a;
    for(int j=adj[a]&rem;j;j&=j-1){
        int b=__builtin_ctz(j);
        if(!checkpm(rem^(1<<b),fixed|((a^b)==1?1<<(a/2):0),used|mark[a][b]))return false;
    }
    return true;
}
int oppos[84],allE;
int pair_id[7][7];
W allbits;
bool evaluate(W G){
    for(int i=0;i<2*m;i++)adj[i]=1<<(i^1);
    for(W t=G;t;t&=t-1){
        int x=firstbit(t);
        adj[lo[x]]|=1<<hi[x];adj[hi[x]]|=1<<lo[x];
    }
    memset(piv,0,sizeof(piv));memset(cover,0,sizeof(cover));
    return checkpm((1<<(2*m))-1,0,0);
}
// Canonical representative for the second cycle. Permute pairs unused in G,
// separately in F and its complement, and choose their orientations freely.
// The queried pair consists of two already used pairs.
W canonical(W bits,int old){
    int partner[14],u=0,v=k;
    int supp=0;
    for(W t=bits;t;t&=t-1){
        int x=firstbit(t);
        partner[lo[x]]=hi[x];partner[hi[x]]=lo[x];
        supp|=1<<(lo[x]/2)|1<<(hi[x]/2);
    }
    if(!(supp&old))return 0;
    int start=2*__builtin_ctz(supp&old);
    int a=start,z=a;
    W ret=0;
    do {
        int b=partner[a],w=b;
        if(!(old>>(b/2)&1)){
            int &j=b/2<k?u:v;
            while(old>>j&1)++j;
            w=2*j++;
        }
        ret|=mark[z][w];
        z=w^1;a=b^1;
    }while(a!=start);
    return ret;
}
// Mode B. Every F-containing matching with a working pair of pins
// must have label 1 in a counterexample with p(M)=0.
bool modeB=false;
vector<W> outer,inner;
void enumPM(int rem,W mask,int fixed){
    if(!rem){
        (((fixed&((1<<k)-1))==((1<<k)-1))?inner:outer).push_back(mask|(W(fixed)<<allE));
        return;
    }
    int a=__builtin_ctz(rem);rem^=1<<a;
    for(int t=adj[a]&rem;t;t&=t-1){
        int b=__builtin_ctz(t);
        enumPM(rem^(1<<b),mask|mark[a][b],fixed|((a^b)==1?1<<(a/2):0));
    }
}
bool addrow(W x){
    W q=(x&allbits)|RHS;
    while(q&&q!=RHS){
        int a=firstbit(q);
        if(!piv[a]){piv[a]=q;break;}
        q^=piv[a];
    }
    return q!=RHS;
}
void dfs(W G,W banned,int root);
void showG(W G){
    for(W t=G;t;t&=t-1){int x=firstbit(t);cout<<"("<<lo[x]<<","<<hi[x]<<"),";}
    cout<<endl;
}
void attemptB(W G,W banned){
    if(++countA==1){cout<<"A witness ";showG(G);}
    evaluate(G);inner.clear();outer.clear();
    enumPM((1<<(2*m))-1,0,0);
    W together[128]={};
    for(W n:outer)for(W t=n;t;t&=t-1)together[firstbit(t)]|=n;
    vector<vector<W>> obstruction;
    for(W n:inner){
        vector<W> pins;
        for(W t=n;t;t&=t-1){
            W u=t&(-t);
            for(W v=(t&(t-1))&~together[firstbit(u)];v;v&=v-1)pins.push_back(u|(v&-v));
        }
        if(pins.size()){
            obstruction.push_back(pins);
            if(!addrow(n)){
                // At least one of these proxy matchings must stop being
                // pinnable. For each proxy, take its hardest pin to cover.
                evaluate(allbits&~banned);
                inner.clear();outer.clear();
                enumPM((1<<(2*m))-1,0,0);
                set<W> choices;
                for(auto &list:obstruction){
                    vector<W> best;
                    bool started=false;
                    for(W pin:list){
                        vector<W> here;
                        for(W msk:outer)if((msk&pin)==pin)here.push_back((msk&allbits)&~G);
                        if(!started||here.size()<best.size()){started=true;swap(best,here);}
                        if(best.empty())break;
                    }
                    choices.insert(best.begin(),best.end());
                }
                for(W q:choices)dfs(G|q,banned,0);
                return;
            }
        }
    }
    cout<<"FOUND B "<<m<<" "<<k<<" "<<g<<endl;showG(G);exit(0);
}
void dfs(W G,W banned,int root=0){
    if(limit&&visited>=limit)return;
    visited++;
    if(!evaluate(G))return;
    valid++;
    vector<int> open;
    for(int p=0;p<P;p++)if(!(cover[X[p]]>>Y[p]&1))
        open.push_back(p);
    if(open.empty()&&!modeB){
        cout<<"FOUND "<<m<<" "<<k<<" "<<g<<" "<<endl;
        for(W t=G;t;t&=t-1){int x=firstbit(t);cout<<"("<<lo[x]<<","<<hi[x]<<"),";}
        cout<<endl;exit(0);
    }
    if(root){
        int a=__builtin_ctz(root),b=__builtin_ctz(root&(root-1));
        int p=pair_id[a][b];
        set<W> reps;
        for(auto c:opts[p]){
            W w=canonical(c,root);
            if(w)reps.insert(w);
        }
        for(auto w:reps)dfs(G|w,banned);
        return;
    }
    for(W t=G;t;t&=t-1){
        int x=firstbit(t);
        if(lo[x]/2<k)banned|=W(1)<<oppos[x];
    }
    for(W t=allbits&~(G|banned);t;t&=t-1){
        W b=t&(-t);
        if(!evaluate(G|b))banned|=b;
    }
    if(open.empty()){attemptB(G,banned);return;}
    vector<W> choices,here;
    int best=100000;
    for(int p:open){
        here.clear();
        for(W c:opts[p])if(!(c&banned)){
            here.push_back(c&~G);
            if(here.size()>=best)break;
        }
        if(here.empty())return;
        if(here.size()<best){best=here.size();swap(here,choices);}
    }
    sort(choices.begin(),choices.end(),[](W a,W b){return wt(a)<wt(b);});
    vector<W> prior;
    for(W c:choices){
        bool skip=false;
        for(W d:prior)if((d&c)==d){skip=true;break;}
        if(skip)continue;
        dfs(G|c,banned);
        prior.push_back(c);
        if(limit&&visited>=limit)break;
    }
}
int main(int argc,char**argv){
    m=atoi(argv[1]);k=atoi(argv[2]);g=atoi(argv[3]);limit=atoll(argv[4]);
    if(m>7||k>m||g>m-2||g<3) return 2;
    modeB=argc>6 && atoi(argv[6]);
    int a=0;
    for(int i=0;i<2*m;i++)for(int j=i+1;j<2*m;j++)if(j!=(i^1)){
        mark[i][j]=mark[j][i]=W(1)<<a;lo[a]=i;hi[a++]=j;
    }
    allE=a;allbits=(W(1)<<a)-1;
    for(int z=0;z<a;z++)oppos[z]=firstbit(mark[lo[z]^1][hi[z]^1]);
    for(int i=0;i<m;i++)listcycles(2*i,2*i+1,1<<i,0);
    for(int i=0;i<m;i++)for(int j=i+1;j<m;j++){
        X[P]=i;Y[P]=j;pair_id[i][j]=P;
        for(auto c:cycles)if(__builtin_popcount(c.supp)>=g&&!(c.supp&(1<<i|1<<j)))
            opts[P].push_back(c.bits);
        sort(opts[P].begin(),opts[P].end(),[](W a,W b){return wt(a)<wt(b);});
        P++;
    }
    // The shortest bad cycle has an arbitrary cyclic F/non-F type.
    // Take the least representative under rotation and reversal.
    for(int mask=1;mask<(1<<g);mask++){
        int f=__builtin_popcount(mask);if(f>k||g-f>m-k)continue;
        bool minimal=true;
        for(int s=0;s<g;s++)for(int d:{-1,1}){
            int w=0;
            for(int i=0;i<g;i++)w|=(mask>>((s+i*d+g)%g)&1)<<i;
            if(w<mask)minimal=false;
        }
        if(!minimal||(argc>5&&atoi(argv[5])!=mask))continue;
        int order[7],u=0,v=k;
        for(int i=0;i<g;i++)order[i]=(mask>>i&1)?u++:v++;
        W b=0;
        for(int i=0;i<g;i++)b|=mark[2*order[i]+1][2*order[(i+1)%g]];
        int supp=0;for(int i=0;i<g;i++)supp|=1<<order[i];
        countA=visited=valid=0;dfs(b,0,supp);
        cout<<"m k g type nodes valid "<<m<<" "<<k<<" "<<g<<" "<<mask<<" "<<visited<<" "<<valid<<" A-nodes "<<countA
            <<((limit&&visited>=limit)?" INCOMPLETE":" done")<<endl;
    }
}
