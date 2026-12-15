// Independent search, round 206. g++ -O3 -std=c++17 ...
#include <iostream>
#include <array>
#include <map>
#include <vector>
#include <algorithm>
#include <numeric>
#include <string>
#include <cstdint>
using namespace std;
using mask=uint64_t;
constexpr int D=15;
using Poly=array<int64_t,D+1>;
using Perm=array<int,D>;
int n,kmin,kmax,mode;
Perm p;
bool single(int inc) {
    int v=0,len=0;
    do {v=(p[v]+inc)%n; ++len;} while(v);
    return len==n;
}
bool canonical(){
    // Keep one dihedral representative for discovering examples only.
    // F can change by an overall sign under this step.
    int inv[D];for(int i=0;i<n;i++)inv[p[i]]=i;
    for(int j=0;j<n;j++)for(int a=0;a<4;a++) {
        int s=(a&1)?-1:1;
        for(int i=0;i<n;i++){
            int z=(j+s*i+n)%n;
            int v=(s*((a&2)?inv[z]:p[z])-s*j+ (a==1?-1:(a==2?-1:0)) +3*n)%n;
            if(v<p[i])return false;
            if(v>p[i])break;
        }
    }
    return true;
}
struct Sample {Perm p;int64_t ways=0;};
struct Class {Sample no,yes;bool out=false;};
map<Poly,Class> seen[D+1];
uint64_t counts[D+1][6],tested;
mask laterMask[2*D],pairmask[D];
Poly polys[D+1]; int success[D+1];
void accum(mask S,int k) {
    int lo=0,hi=0;
    int64_t coeff[4*D+1]; int64_t *a=coeff+2*D;a[0]=1;
    mask rem=S;
    while(rem) {
        int dc=0;
        int cur=__builtin_ctzll(rem),st=cur;
        do {
            rem &= ~(mask(1)<<cur);
            dc+=1-2*(cur&1);
            mask T=S&laterMask[cur];
            cur=__builtin_ctzll(T?T:S);
        }while(cur!=st);
        if(dc==0)return;
        if(dc>0) {
            fill(a+hi+1,a+hi+1+dc,0);
            for(int i=hi;i>=lo;i--)a[i+dc]-=a[i];
            hi+=dc;
        }else{
            fill(a+lo+dc,a+lo,0);
            for(int i=lo;i<=hi;i++)a[i+dc]-=a[i];
            lo+=dc;
        }
    }
    success[k]+=hi==k;
    for(int i=0;i<=hi;i++)polys[k][i]+=a[i];
}
void search_sub(mask S,int k,int i) {
    if(k>=kmin) accum(S,k);
    if(k==kmax)return;
    for(;i<n && k+n-i>=kmin;i++)search_sub(S|pairmask[i],k+1,i+1);
}
void printp(const Perm& p){for(int j=0;j<n;j++)cout<<p[j]<<" ";}
void test(){
    ++tested;
    for(int i=0;i<n;i++){
        int x=2*i,y=2*p[i]+1;
        laterMask[x]=~mask(0)<<(y+1);laterMask[y]=~mask(0)<<(x+1);
        pairmask[i]=(mask(1)<<x)|(mask(1)<<y);
    }
    for(int k=kmin;k<=kmax;k++){polys[k].fill(0);success[k]=0;}
    search_sub(0,0,0);
    for(int k=kmin;k<=kmax;k++){
        auto &f=polys[k];
        bool y=success[k]!=0;
        counts[k][y]++;
        if(f[k]!=0) continue;
        counts[k][2+y]++;
        if(f==Poly{})counts[k][4+y]++;
        auto &c=seen[k][f];
        if(y && !c.yes.ways)c.yes={p,success[k]};
        if(!y && !c.no.ways)c.no={p,1};
        if(!c.out && c.yes.ways && c.no.ways) {
            c.out=true;
            cout<<"collision n="<<n<<" k="<<k<<" mode="<<mode<<" YES ways="<<c.yes.ways<<" p=";
            printp(c.yes.p);cout<<" | NO p=";printp(c.no.p);cout<<" | coeff. 0..k ";
            for(int j=0;j<=k;j++)cout<<f[j]<<" ";cout<<endl;
        }
    }
}
void rec(int i,mask cols) {
    if(i==n){
        if((mode!=2 || (single(0)&&single(1)))&&canonical()) test();
        return;
    }
    const mask pool=cols;
    while(cols){
        int j=__builtin_ctzll(cols);cols&=cols-1;
        if(mode && (j==i||(j+1)%n==i))continue;
        p[i]=j;
        if(mode==2 && i<n-1) {
            bool closed=false;
            for(int d=0;d<2;d++){
                int t=(j+d)%n;
                while(t<i)t=(p[t]+d)%n;
                if(t==i){closed=true;break;}
            }
            if(closed) continue;
        }
        rec(i+1,pool^(mask(1)<<j));
    }
}
int main(int argc,char**argv){
    if(argc<3)return 1;
    n=atoi(argv[1]);mode=atoi(argv[2]);kmin=argc>=4?atoi(argv[3]):1;kmax=argc>=5?atoi(argv[4]):n;
    if(n<1 || n>D || kmin<1 || kmax>n || kmin>kmax || mode<0 || mode>2)return 1;
    rec(0,(mask(1)<<n)-1);
    cout<<"n="<<n<<" mode="<<mode<<" orbits="<<tested<<" k: no yes no-top yes-cancel no-zero yes-zero\n";
    for(int k=kmin;k<=kmax;k++) {
        cout<<k<<": "; for(auto t:counts[k])cout<<t<<" "; cout<<"\n";
    }
}
