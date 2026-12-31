// Interface colours in F2^2. A forest hangs off one unlabelled root.
#include <cassert>
#include <cstdint>
#include <iostream>
#include <algorithm>
#include <vector>
#include <array>
#include <map>
#include <unordered_set>
#include <string>
#include <set>
using namespace std;
using U=unsigned;
using W=uint16_t;
constexpr U p[4]={1,4,5,9};
W zmask[4],trans[16][65536];
struct state{
    int sum,span;
    array<W,12> a;
    int size() const {int s=0;for(W u:a)s+=__builtin_popcount(u);return s;}
};
int lo(U x){return __builtin_ctz(x);}
int dot(int p,int q){return p&&q&&p!=q;}
int sign(int p,int q){return dot(p&3,q&3)^dot(p>>2,q>>2);}
int ext(int u){return u?(1<<u):0;}
int addspan(int a,int b){return __builtin_popcount(a|b)>=2?14:a|b;}
void init(){
    for(int i=0;i<4;i++)for(int q=0;q<16;q++)zmask[i]|=sign(p[i],q)<<q;
    for(int q=0;q<16;q++)for(U m=1;m<=65535;m++)trans[q][m]=trans[q][m&(m-1)]|(1<<(lo(m)^q));
}
W sumset(W x,W y){
    U r=0;
    if(__builtin_popcount(x)>__builtin_popcount(y))swap(x,y);
    for(U z=x;z;z&=z-1){r|=trans[lo(z)][y];if(r==65535)break;}
    return r;
}
state join(const state& A,const state& B){
    state C;C.sum=A.sum^B.sum;C.span=addspan(A.span,B.span);
    for(int j=0;j<12;j++)C.a[j]=sumset(A.a[j],B.a[j]);
    return C;
}
state attach(const state& A,int u,bool message){
    state B;B.sum=A.sum^u;B.span=addspan(A.span,ext(u));
    for(int j=0;j<4;j++){
        W m=zmask[j],t[3];U delta=((u&1)?1:0)|((u&2)?4:0);
        for(int k=0;k<3;k++)t[k]=trans[delta*(k+1)][A.a[3*j+k]];
        for(int k=0;k<3;k++)B.a[3*j+k]=(t[k]&~m)|(message?(m&(t[(k+1)%3]|t[(k+2)%3])):0);
    }
    return B;
}
int transform(int u,int x,int y){
    auto f=[&](int r){return ((r&1)?x:0)^((r&2)?y:0);};
    return f(u&3)|(f(u>>2)<<2);
}
using relation=array<W,16>;
using Graph=vector<U>;
using Mask=uint64_t;
string rooted(const Graph& A,int v,int prev){
    vector<string> children;
    for(U m=A[v];m;m&=m-1)if(lo(m)!=prev)children.push_back(rooted(A,lo(m),v));
    sort(children.begin(),children.end());
    string s="(";
    for(auto &t:children)s+=t;
    return s+")";
}
string canon(const Graph& A){
    string r=rooted(A,0,-1);
    for(int i=1;i<int(A.size());i++)r=min(r,rooted(A,i,-1));
    return r;
}
void order(const Graph& H,int v,int prev,int index,vector<int>& parent,vector<bool>& leaf){
    int k=parent.size();parent.push_back(index);leaf.push_back(__builtin_popcount(H[v])==1);
    for(U m=H[v];m;m&=m-1)if(lo(m)!=prev)order(H,lo(m),v,k,parent,leaf);
}
unordered_set<Mask> patterns;
uint64_t trials;
Mask summarize(const state& A){
    auto X=attach(A,A.sum,false);
    Mask m=0;
    for(int i=0;i<4;i++)m|=Mask((X.a[3*i]|X.a[3*i+1]|X.a[3*i+2])&~1u)<<(16*i);
    return m;
}
relation recover(Mask m){
    relation R={};
    for(int i=0;i<4;i++)for(U c=(m>>(16*i))&65535;c;c&=c-1)
        for(int x=1;x<=3;x++)for(int y=1;y<=3;y++)if(x!=y)
            R[transform(p[i],x,y)]|=1u<<transform(lo(c),x,y);
    return R;
}
void run(const Graph& H){
    vector<int> parent;vector<bool> leaf;
    int r=0;while(__builtin_popcount(H[r])!=1)r++;
    order(H,r,-1,-1,parent,leaf);assert(parent.size()==H.size());
    int n=H.size();vector<state> packet(n);
    for(auto &h:packet){h.sum=h.span=0;h.a.fill(1);}
    auto recurse=[&](auto& self,int i)->void{
        if(!i){
            if(!packet[0].sum||packet[0].span!=14)return;
            ++trials;
            Mask m=summarize(packet[0]);
            patterns.insert(m);
            return;
        }
        int k=parent[i];
        state save=packet[k];
        for(int u=leaf[i]?1:0;u<4;u++){
            auto B=attach(packet[i],u,true);
            packet[k]=join(save,B);
            self(self,i-1);
        }
        packet[k]=save;
    };
    recurse(recurse,n-1);
}
int main(int argc,char**argv){
    init();int end=argc==2?atoi(argv[1]):10;assert(3<=end&&end<=14);
    vector<Graph> prev={Graph(1)};
    for(int n=2;n<=end;n++){
        map<string,Graph> A;
        for(auto H:prev)for(int i=0;i<n-1;i++){
            auto G=H;G.push_back(1u<<i);G[i]|=1u<<(n-1);A[canon(G)]=G;
        }
        prev.clear();trials=0;
        for(auto &entry:A){prev.push_back(entry.second);run(entry.second);}
        cout<<"order "<<n<<" trees "<<A.size()<<" assignments "<<trials<<" profiles "<<patterns.size()<<endl;
    }
    vector<Mask> sorted(patterns.begin(),patterns.end()),minimal;
    sort(sorted.begin(),sorted.end(),[](Mask x,Mask y){return __builtin_popcountll(x)<__builtin_popcountll(y);});
    for(auto z:sorted){
        bool accept=true;
        for(auto y:minimal)if((z&y)==y){accept=false;break;}
        if(accept)minimal.push_back(z);
    }
    cout<<"minimal "<<minimal.size()<<endl;
    int minfound=10000;
    for(auto a:minimal)for(auto b:minimal){
        auto A=recover(a),B=recover(b);int ct=0;
        for(int x=1;x<=15;x++)for(U t=A[x];t;t&=t-1)ct+=((B[lo(t)]>>x)&1);
        if(!ct){cout<<"gap "<<a<<" "<<b<<endl;return 1;}
        minfound=min(minfound,ct);
    }
    cout<<"min common "<<minfound<<endl;
}
