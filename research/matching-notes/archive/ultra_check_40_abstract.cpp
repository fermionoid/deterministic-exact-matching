// All pairs of unlabelled trees (canonical from rooted words) and every even cross block.
// Exclude by a constructive two-vector test. Check every survivor by exhaustive support.
#include <algorithm>
#include <array>
#include <map>
#include <iostream>
#include <cassert>
#include <vector>
#include <string>
using namespace std;
using W=unsigned;
using Count=uint64_t;
constexpr int MAX=18;
using Graph=array<W,MAX>;
int lo(W s){return __builtin_ctz(s);}
int wt(W s){return __builtin_popcount(s);}
void edge(Graph &H,int i,int j){W e=(1u<<i)|(1u<<j);H[i]^=e;H[j]^=e;}
string rooted(Graph const& H,int i,int from){
    vector<string> kids;
    for(W T=H[i]&~(1u<<i);T;T&=T-1){
        int j=lo(T);
        if(j!=from)kids.push_back(rooted(H,j,i));
    }
    sort(kids.begin(),kids.end());string s="(";
    for(auto &K:kids)s+=K;
    return s+")";
}
string canon(Graph const& H,int n){
    string out=rooted(H,0,-1);
    for(int i=1;i<n;i++)out=min(out,rooted(H,i,-1));
    return out;
}
vector<vector<Graph>> trees(int N){
    vector<vector<Graph>> T(N+1);
    T[1].push_back({});
    for(int k=2;k<=N;k++){
        map<string,Graph> all;
        for(auto &h:T[k-1])for(int i=0;i<k-1;i++){
            auto z=h;edge(z,i,k-1);all[canon(z,k)]=z;
        }
        for(auto &it:all)T[k].push_back(it.second);
    }
    return T;
}
int rankRows(Graph H,int n,W mask){
    int p=0;
    while(mask&&p<n){
        W bit=mask&-mask;mask^=bit;
        int k=p;while(k<n&&!(H[k]&bit))k++;
        if(k==n)continue;
        swap(H[p],H[k]);
        for(int i=p+1;i<n;i++)if(H[i]&bit)H[i]^=H[p];
        p++;
    }
    return p;
}
// Let x be the indicator of S, y=1 off S. Solve the local determinant equation on S.
bool witness(Graph const& L,int n,W S,W z){
    W basis[MAX]={},rhs=(1u<<n);
    for(W T=S;T;T&=T-1){
        int i=lo(T);
        W row=(L[i]&S)^((z>>i&1)?(rhs|(1u<<i)):0);
        while(row){
            if(row==rhs)return false;
            auto &f=basis[lo(row)];
            if(!f){f=row;break;}
            row^=f;
        }
    }
    return true;
}
bool color(Graph const& L,int n,W A){
    W z=0,S=0,N=(1u<<n)-1;
    // Gray order. Heavy supports occur early by starting from the full set.
    S=N;
    for(W t=1;t<=N;t++){
        int i=lo(t);S^=1u<<i;z^=L[i];
        if(z&~S||!z)continue;
        if(witness(L,n,S,z))return true;
    }
    return false;
}
W fullSupport(Graph const& L,int n){
    W N=(1u<<n)-1;
    vector<W> support(N+1);
    W x=0,y=0;
    for(W t=1;t<=N;t++){
        int i=lo(t);x^=1u<<i;y^=L[i];
        if(y&~x)continue;
        for(W T=N^x;;T=(T-1)&(N^x)){
            W d=y|T;
            support[d]|=x;
            if(d&&support[d]==N)return d;
            if(!T)break;
        }
    }
    return 0;
}
void check(int n,int a,vector<vector<Graph>> const& T){
    int b=n-a;
    assert((a-1)*(b-1)<63);
    W A=(1u<<a)-1,N=(1u<<n)-1;
    Count total=0,eligible=0,noColor=0,unique=0;
    for(size_t i=0;i<T[a].size();i++)for(size_t j=(a==b?i:0);j<T[b].size();j++){
        Graph L=T[a][i];
        for(int u=0;u<b;u++)L[a+u]=T[b][j][u]<<a;
        Count end=1ull<<((a-1)*(b-1));total+=end;
        for(Count t=1;t<end;t++){
            int p=__builtin_ctzll(t),u=p/(b-1),v=a+p%(b-1);
            // Toggle the rectangle (u,a-1) x (v,n-1).
            W R=(1u<<v)|(1u<<(n-1)),C=(1u<<u)|(1u<<(a-1));
            L[u]^=R;L[a-1]^=R;L[v]^=C;L[n-1]^=C;
            W q=0;bool high=false;
            for(int h=0;h<a;h++){
                W r=L[h]>>a;
                if(r&&q&&r!=q){high=true;break;}
                q|=r;
            }
            if(!high||rankRows(L,n,N)!=n-2)continue;
            eligible++;
            if(color(L,n,A))continue;
            noColor++;
            if(fullSupport(L,n))continue;
            unique++;
            if(unique<=3){
                cout<<"counter "<<a<<" "<<b<<" rank "<<rankRows(L,a,N^A)<<" L";
                for(int h=0;h<n;h++)cout<<" "<<L[h];
                cout<<endl;
            }
        }
    }
    cout<<n<<" "<<a<<" "<<b<<" "<<T[a].size()<<" "<<T[b].size()<<" "<<total<<" "<<eligible<<" "<<noColor<<" "<<unique<<endl;
}
int main(int argc,char**argv){
    assert(argc>=3);
    int l=atoi(argv[1]),r=atoi(argv[2]);
    assert(l>=6&&l<=r&&r<=MAX);
    auto T=trees(r-3);
    for(int n=l;n<=r;n++)for(int a=3;a<=n/2;a++){
        if(argc>3&&a>atoi(argv[3]))continue;
        check(n,a,T);
    }
}
