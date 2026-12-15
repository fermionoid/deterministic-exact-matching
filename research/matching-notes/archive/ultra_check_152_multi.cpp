#define ULTRA152_MULTI
// Independent round 152. Reuse private pricing and local boundary tables only.
#include <cstdio>
#include <cstdarg>
#include <string>
using namespace std;
string kept;
int savefmt(const char* fmt,...){
    char line[256];va_list args;
    va_start(args,fmt);int n=vsnprintf(line,sizeof(line),fmt,args);va_end(args);
    kept+=line;return n;
}
#include <random>
#include <iostream>
#include <map>
#define printf savefmt
#include "ultra_check_152_local.cpp"
#undef printf
int finishF[8];
int minalt=0;
int trial[8],yes[8],capped[8],GMAX,extra;
vector<Local> tpl[8],mapped[8];
int code[8][10],path[8],cols[8];
string tok[8];
void combos(int i,int first,int prev,mask T,int U){
    if(i==n){if(first==prev)R.push_back(T|!prev);return;}
    auto& L=mapped[i][path[i]];
    for(auto& opt:L.A){
        if(i&&opt.a!=prev)continue;
        if(i==n-1&&opt.b!=first)continue;
        if(U&opt.right)continue;
        int V=U|opt.right;
        if((V^(V>>1))&finishF[i])continue;
        combos(i+1,i?first:opt.a,opt.b,T|(opt.used<<edgebase[i]),V);
    }
}
bool check(int z){
    trial[z]++;
    d=1;Q.clear();
    for(int i=0;i<n;i++){
        edgebase[i]=d;
        int h=mapped[i][path[i]].ports;
        Q.push_back((((1ull<<h)-1)<<d)|1);
        d+=h;
    }
    if(d>63)abort();
    R.clear();combos(0,0,0,0,0);
    sort(R.begin(),R.end());R.erase(unique(R.begin(),R.end()),R.end());
    N=R.size();Basis B;bool ok=true;
    for(auto a:Q){if(!binary_search(R.begin(),R.end(),a))abort();ok&=B.add(a);}
    for(mask a:Q)for(mask b:Q)if(a<b)for(mask v:R)
        if(!(v&~(a|b))&&(v&1)&&binary_search(R.begin(),R.end(),a+b-v))ok&=B.add(v);
    if(!ok)return false;
    nodes=0;kept.clear();
    if(solve(B)){
        ++yes[z];
        if(z==n){
            cout<<kept<<"physical "<<N<<" "<<nodes<<" ";
            for(int i=0;i<n;i++)cout<<tok[i]<<":"<<mapped[i][path[i]].name<<" ";
            cout<<endl;
        }
        return true;
    }
    if(nodes>limit)capped[z]++;
    return false;
}
void prepare(int h){
    if(!tpl[h].empty())return;
    Local ideal{"C",h+1,{},{}};
    ideal.A.push_back({0,0,0,0,0});
    for(int v=0;v<(1<<(h+1));v++){
        int F=0;
        for(int j=0;j<h;j++)F|=((v>>j)&3)<<(2*j);
        ideal.A.push_back({1-(v&1),1-(v>>h),F,0,(mask)v});
    }
    tpl[h].push_back(ideal);
    options.clear();lists(h,min(h-1+extra,GMAX));
    for(auto &o:options){
        int adj=0;
        for(int j=1;j<o.chain.size();j++)if(o.chain[j]&&o.chain[j-1])adj++;
        if(adj<=extra && o.ports>=h+1+max(0,minalt))tpl[h].push_back(o);
    }
    cerr<<"h="<<h<<" templates "<<tpl[h].size()-1<<endl;
}
void setup(){
    int done=0;
    for(int i=n-1;i>=0;i--){
        finishF[i]=0;int h=tok[i].size();
        for(int j=0;j<h;j++){
            char c=tok[i][j];int v=tolower(c)-'a',u=2*v+(c>='a');
            if(v>=15)abort();code[i][j]=u;
            if(!(done&(1<<v)))finishF[i]|=1<<(v*2);
            done|=1<<v;
        }
        prepare(h);mapped[i]=tpl[h];
        for(auto& o:mapped[i])for(auto& a:o.A){
            a.right=0;
            for(int v=a.left;v;v&=v-1){
                int t=__builtin_ctz(v);a.right|=1<<(code[i][t/2]^(t&1));
            }
        }
        path[i]=0;cols[i]=i;
    }
    stable_sort(cols,cols+n,[](int a,int b){return tok[a].size()<tok[b].size();});
}
bool search(int z){
    if(z==n&&minalt<0){
        int good=0;for(int i=0;i<n;i++)good+=mapped[i][path[i]].ports>tok[i].size()+1;
        if(good<-minalt)return false;
    }
    if(!check(z))return false;
    if(z==n)return true;
    int i=cols[z];
    for(path[i]=1;path[i]<mapped[i].size();path[i]++)if(search(z+1))return true;
    path[i]=0;return false;
}
int main(int argc,char**argv){
    n=argc>4?atoi(argv[4]):4;limit=atoi(argv[1]);GMAX=atoi(argv[2]);extra=argc>3?atoi(argv[3]):0;
    if(argc>6)minalt=atoi(argv[6]);
    int count=0;
    while(cin>>tok[0]){
        for(int i=1;i<n;i++)cin>>tok[i];
        setup();if(search(0)&&(argc<=5||string(argv[5])=="first"))break;
        if((++count%10000)==0)cerr<<"inputs "<<count<<" full "<<trial[4]<<endl;
    }
    for(int i=0;i<=n;i++)cerr<<"depth "<<i<<" tests "<<trial[i]<<" passed "<<yes[i]<<" capped "<<capped[i]<<endl;
}
