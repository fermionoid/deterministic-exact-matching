// Verify the weak decomposition obstruction. P=+1, Q is q, 
// d(v)=1 iff Q-out and P-out are at opposite ports.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
using namespace std;
using U=uint64_t;
constexpr int N=31;
int cap=N;
int n,q[N],at[N],perm[N],inc[N][4];
long long words,cands,dtested,visits;
U solution,mask[2*N];
int par[2*N];
inline U bit(int x){return U(1)<<x;}
inline int root(int x){while(x!=par[x])x=par[x];return x;}
struct Change{
    U old;
    int x=-1,y;
    bool pair(int a,int b,U mark,int &num){
        int i=root(a),j=root(b);
        if((mask[i]|mask[j])&mark)return false;
        if(i!=j&&(mask[i]&mask[j]))return false;
        x=i;y=j;
        old=mask[x];
        mask[x]|=mask[y]|mark;
        par[y]=x;
        num+=(x==y);
        return true;
    }
    void undo(){
        if(x>=0){mask[x]=old;par[y]=y;}
    }
};
bool test(int j,int nc,U S,U d){
    ++visits;
    if(j==n){if(nc>=3){solution=S;return true;}return false;}
    int i=perm[j],*v=inc[i];
    for(int sw=0;sw<2;sw++){
        if(sw&&__builtin_popcountll(S)>=cap)continue;
        if(!sw&&n-j+__builtin_popcountll(S)<=2)continue;
        int k=sw?((d>>i&1)?2:3):1;
        int l=k==1?2:1,r=k==3?2:3;
        Change a,b;
        int cnt=nc;
        bool ok=a.pair(v[0],v[k],bit(i),cnt)&&b.pair(v[l],v[r],bit(i),cnt)&&
            test(j+1,cnt,sw?S|bit(i):S,d);
        b.undo();a.undo();
        if(ok)return true;
    }
    return false;
}
bool prime(){
    for(int i=0;i<n;i++){
        U M=0;
        for(int j=0;j<n-2;j++){
            M|=bit(q[(i+j)%n]);
            if(j && __builtin_popcountll(M&~((M<<1)|(M>>(n-1))))==1)return false;
        }
    }
    return true;
}
bool canonical(){
    // P rotations/reflections, Q rotation/reversal. Also exchange P,Q.
    for(int i=0;i<n;i++)at[q[i]]=i;
    for(auto p:{q,at})for(int j=0;j<n;j++)for(int a:{1,-1})for(int b:{1,-1}){
        for(int i=1;i<n;i++){
            int x=(b*(p[(j+a*i+n)%n]-p[j])+n)%n;
            if(x<q[i])return false;
            if(x>q[i])break;
        }
    }
    return true;
}
void setup(){
    for(int i=0;i<n;i++){
        inc[i][0]=(i+n-1)%n;inc[i][1]=i;
        inc[q[i]][2]=n+(i+n-1)%n;inc[q[i]][3]=n+i;
        perm[i]=i;
    }
    for(int i=0;i<2*n;i++){par[i]=i;mask[i]=0;}
}
void inspect(){
    ++words;setup();
    vector<unsigned char> done(bit(n));
    for(U d=0;d<bit(n);d++)if(!done[d]){
        ++dtested;
        if(test(0,0,0,d)){
            U freebits=(bit(n)-1)^solution;
            for(U a=freebits;;a=(a-1)&freebits){
                done[a|(d&solution)]=1;
                if(!a)break;
            }
        }else{
            ++cands;
            if(cands>1)continue;
            cout<<"weak n="<<n<<" d="<<d<<" Q ";
            for(int i=0;i<n;i++)cout<<q[i]<<" ";
            cout<<endl;
        }
    }
}
void gen(int t,U avail){
    if(t==n){if(canonical())inspect();return;}
    for(U a=avail;a;a&=a-1){
        int v=__builtin_ctzll(a);
        if(t==1&&v>n/2)continue;
        q[t]=v;
        U M=bit(v);
        bool ok=true;
        for(int j=t-1;j>=0&&t+1-j<=n-2;j--){
            M|=bit(q[j]);
            if(__builtin_popcountll(M&~((M<<1)|(M>>(n-1))))==1){ok=false;break;}
        }
        if(ok)gen(t+1,avail^bit(v));
    }
}
int main(int argc,char**argv){
    if(argc<2)return 1;
    n=atoi(argv[1]);if(n<4||n>N)return 1;
    if(argc>2 && string(argv[2])=="chain"){
        if(n<8||n%2)return 1;
        int t=0;
        for(int i:{0,2,4,1})q[t++]=i;
        for(int i=5;i<n;i+=2)q[t++]=i;
        q[t++]=3;for(int i=6;i<n;i+=2)q[t++]=i;
        assert(t==n);
        U d=(bit(n)-1)^56;
        setup();
        cout<<"n="<<n<<" prime="<<prime()<<" d="<<d;
        for(cap=3;cap<=n;cap++)if(test(0,0,0,d)){
            cout<<" min="<<cap<<" S=";
            for(int i=0;i<n;i++)if(solution&bit(i))cout<<i<<",";
            break;
        }
        cout<<" nodes="<<visits<<endl;
        return 0;
    }
    if(argc>3)cap=atoi(argv[3]);
    if(argc==2 || !atoi(argv[2]))gen(1,bit(n)-2);
    else if(atoi(argv[2])>0){
        mt19937 rd(238);
        iota(q,q+n,0);
        int num=atoi(argv[2]);
        for(int j=0;j<num;){
            shuffle(q+1,q+n,rd);if(!prime())continue;
            j++;inspect();
        }
    }else{
        int step=-atoi(argv[2]);if(gcd(n,step)!=1)return 1;
        for(int i=0;i<n;i++)q[i]=(step*i)%n;
        if(prime())inspect();
    }
    cerr<<"limit="<<cap<<" n="<<n<<" words="<<words<<" starts="<<dtested<<" nodes="<<visits<<" weak="<<cands<<endl;
}
