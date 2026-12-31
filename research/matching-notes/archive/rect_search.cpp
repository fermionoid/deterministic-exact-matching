#include <vector>
#include <set>
#include <algorithm>
#include <iostream>
#include <numeric>
#include <array>
#include <map>
#include <random>
#include <unordered_set>
using namespace std;
using U=unsigned;
using V=vector<int>;
using Q=pair<int,int>;
int n,p;
U F;
long long total,tests,fails,infgap,ntree;
int mate[26],chord[26];
vector<Q> edges;
bool forbid[13][13];
vector<U> good[26],low[26];
vector<vector<Q>> color;
vector<U> maskcolor;
unsigned int stamp[1<<24],iter;
int pop(U a){return __builtin_popcount(a);}
int which(U a){return __builtin_ctz(a);}
bool alt(U v){
    if(!v)return false;
    int a=which(v),last=a;
    v&=v-1;
    while(v){
        int x=which(v);
        if(!((x^last)&1))return false;
        last=x;
        v&=v-1;
    }
    return true;
}
bool cover(U v){
    if(!v)return true;
    if(stamp[v]==iter)return false;
    auto& L=good[which(v)];
    for(U s:L)if(!(s&~v)&&cover(v^s))return true;
    stamp[v]=iter;return false;
}
void show(bool gap){
    cout<<n<<" "<<(gap?"gap":"finite")<<" ";
    for(auto &B:color){
        for(auto [x,y]:B)cout<<x<<","<<y<<";";
        cout<<" ";
    }
    cout<<endl;
}
void rows(int k,U s){
    if(k==(int)color.size()){
        if(!alt(s))return;
        good[which(s)].push_back(s);return;
    }
    for(auto [x,a]:color[k])for(auto [b,y]:color[k])
        rows(k+1,s|(1u<<x)|(1u<<y));
    rows(k+1,s);
}
bool span(){
    U basis[26]={};
    auto add=[&](U s){
        while(s){
            int j=which(s);
            if(!basis[j]){basis[j]=s;return true;}s^=basis[j];
        }
        return false;
    };
    for(int i=0;i<2*n;i++)for(U s:good[i])add(s);
    return !add(F);
}
void test(){
    tests++;
    for(int i=0;i<2*n;i++)good[i].clear();
    rows(0,0);iter++;
    if(cover(F))return;
    fails++;
    if(!span()){show(true);infgap++;if(infgap>12)exit(0);}
    else if(fails<=300)show(false);
}
void colorings(U a,int k){
    if(pop(a)<2*k)return;
    if(!k){
        auto old=color.size();
        for(;a;a&=a-1)color.push_back({edges[which(a)]});
        test();
        color.resize(old);return;
    }
    int i=which(a);a&=a-1;
    color.push_back({edges[i]});colorings(a,k);color.pop_back();
    for(U b=a;b;b&=b-1){
        int j=which(b);if(forbid[i][j])continue;
        Q e=edges[j];
        for(int two=0;two<2;two++){
            color.push_back({edges[i],e});
            colorings(a^(1u<<j),k-1);
            color.pop_back();swap(e.first,e.second);
        }
    }
}
V canon(const V &M){
    int N=M.size();V L=M;
    for(int s=0;s<N;s++)for(int d:{1,-1}){
        V C;
        for(int i=0;i<N;i++)C.push_back(((M[(s+d*i+N)%N]-s)*d+N)%N);
        L=min(L,C);
    }
    return L;
}
set<V> trees(int t){
    if(t==1)return {{1,0}};
    set<V> R;
    for(const V&M:trees(t-1)){
        int a=M.size();
        for(int j=0;j<a;j++){
            V W(a+2);
            auto shift=[&](int i){return i+(i>=j)+(i>j);};
            for(int i=0;i<a;i++)W[shift(i)]=shift(M[i]);
            W[j]=j+2;W[j+2]=j;
            R.insert(canon(W));
        }
    }
    return R;
}
void prep(const V &M){
    edges.clear();
    for(int i=0;i<2*n;i++)if(M[i]>i){
        chord[M[i]]=chord[i]=edges.size();edges.push_back({i,M[i]});
    }
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)forbid[i][j]=false;
    for(auto [a,b]:edges){
        V A;for(int i=a+1;i<b;i++)if(M[i]<a||M[i]>b)A.push_back(chord[i]);
        for(int k=2;k<(int)A.size();k++)forbid[A[k-2]][A[k]]=forbid[A[k]][A[k-2]]=true;
    }
}
int main(int argc,char**argv){
    int c=atoi(argv[1]),d=atoi(argv[2]);p=atoi(argv[3]);
    for(n=c;n<=d;n++){
        ntree=tests=fails=infgap=0;F=(1u<<(2*n))-1;
        auto T=trees(n);cerr<<"trees "<<n<<" "<<T.size()<<endl;
        for(const V&M:T){ntree++;prep(M);colorings((1u<<n)-1,p);}
        cerr<<"done "<<n<<" "<<p<<" "<<ntree<<" "<<tests<<" "<<fails<<" "<<infgap<<endl;
    }
}
