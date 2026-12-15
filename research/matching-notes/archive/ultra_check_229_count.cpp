// Independent search. Relabel so P(i)=i+1, quotient by cyclic shifts.
#include <iostream>
#include <vector>
#include <string>
#include <algorithm>
#include <cstdlib>
#include <cstring>
#include <chrono>
#include <cstdint>
using namespace std;
const int N=27;
int n,F,shift0, Q[N],R[N], Qmask[N], Pmask[N], cols[N];
long long canonical=0, allgraphs=0;
long long ct[N][7], pmct=0;
inline int pc(int m){return __builtin_popcount(unsigned(m));}
inline int bit(int i){return 1<<i;}
inline int idx(int v){return __builtin_ctz(unsigned(v));}
struct item {int p,q,sign;};
vector<item> TT[N];
int bal[N][N];
int mutual;
int limit_print=30, printed=0;
bool print_extra=false;

const int mod=1000003;
int inv(int x){
    int r=1;
    for(int k=mod-2;k;k>>=1){
        if(k&1) r=(long long)r*x%mod;
        x=(long long)x*x%mod;
    }
    return r;
}
int det(int p, int q, int a, int b, int y) {
    int M[N][N]={},ans=1;
    for (int i=0;i<n;i++){
        M[i][i]=y;
        if(!(p&bit(i))) M[i][(i+1)%n]=mod-a, M[i][i]+=a;
        if(!(q&bit(i))) M[i][Q[i]]=mod-b, M[i][i]+=b;
    }
    for(int i=0;i<n;i++){
        if(!M[i][i]){
            int j=i+1;
            while(j<n && !M[j][i])++j;
            if(j==n)return 0;
            for(int h=i;h<n;h++) swap(M[i][h],M[j][h]);
            ans=mod-ans;
        }
        int v=inv(M[i][i]);
        ans=(long long)ans*M[i][i]%mod;
        for(int j=i+1;j<n;j++)if(M[j][i]){
            int c=(long long)(mod-M[j][i])*v%mod;
            for(int h=i+1;h<n;h++)M[j][h]=(M[j][h]+(long long)c*M[i][h])%mod;
        }
    }
    return ans;
}
bool test(int d,int a,int b,int y){
    int sums[N]={};
    for(auto t:TT[d]){
        int j=pc(t.p);
        sums[j]=(sums[j]+t.sign*det(t.p,t.q,a,b,y))%mod;
    }
    for(int j=1;j<d;j++)if(sums[j])return false;
    return true;
}
void emit(int d, bool full) {
    if(full || printed++ < limit_print){
        cout<<(full?"candidate_all":"candidate_unit")<<" "<<n<<" "<<d<<" "<<TT[d].size()<<"  ";
        for(int j=0;j<n;j++)cout<<Q[j]<<(j+1==n?'\n':' ');
        cout.flush();
    }
}
void inspect(){
    // Each permutation consists of loops off T and the arcs of T.
    // Sign is inversion parity times (-1)^{|T|}.
    for (int d=2;d<n;d++){
        if(!TT[d].size()) continue;
        auto& z=ct[d]; z[0]++; pmct+=TT[d].size();
        int j=1;
        for(;j<d;j++)if(bal[d][j])break;
        if(j<d)continue;
        z[1]++;
        // Whether every first arc condition on the top term still cancels.
        int pins[N][2*N]={};
        for(auto t:TT[d]){
            int h=pc(t.p);
            for(int mask=t.p;mask;mask&=mask-1) pins[h][idx(mask)]+=t.sign;
            for(int mask=t.q;mask;mask&=mask-1) pins[h][n+idx(mask)]+=t.sign;
        }
        bool flat=true;
        for(int h=1;h<d;h++)for(int i=0;i<2*n;i++)if(pins[h][i])flat=false;
        z[6]+=flat;
        if(flat){
            cout<<"PIN "<<n<<" "<<d<<" "<<TT[d].size();
            for(int i=0;i<n;i++)cout<<" "<<Q[i];
            cout<<"\n";
        }
        // y^(n-2) after cancellation of the diagonal-only part.
        int b[N]={};
        if(mutual)for(auto t:TT[d]){
            int avail=mutual & ~t.p & ~((t.q>>1)|((t.q&1)<<(n-1)));
            b[pc(t.p)]+=pc(avail)*t.sign;
        }
        for(j=1;j<d;j++) if(b[j])break;
        if(j<d)continue;
        z[2]++;
        if(print_extra){
            cout<<"C "<<n<<" "<<d<<" "<<TT[d].size();
            for(int i=0;i<n;i++)cout<<" "<<Q[i];
            cout<<"\n";
        }
        if(!test(d,1,1,3))continue;
        z[3]++;
        if(!test(d,1,1,11))continue;
        z[4]++;
        bool full=test(d,2,5,7)&&test(d,13,3,31);
        z[5]+=full;
        emit(d,full);
    }
}
void ways(int rows,int used,int p,int q,int minus){
    // Choose a row; if any row would have no unused image, abandon here.
    if(rows==0){
        const int d=pc(p|q);
        if(d>=2 && d<n){
            int sg=((minus^d)&1)?-1:1;
            TT[d].push_back({p,q,sg});
            bal[d][pc(p)]+=sg;
        }
        return;
    }
    int next=0,best=4;
    for(int s=rows;s;s&=s-1) {
        int i=idx(s);
        int num=pc(cols[i]&~used);
        if(num<best){
            if(!num)return;
            next=i;best=num;
            if(best==1)break;
        }
    }
    int v=bit(next), rowpar=pc((v-1)&~rows);
    for(int choices=cols[next]&~used; choices; choices&=choices-1){
        int u=choices&-choices;
        // Appending (row i, column j) to a list of pairs changes
        // inv(row-list)+inv(col-list) by the number of smaller prior indices mod 2.
        ways(rows^v,used|u,p|(u==Pmask[next]?v:0),q|(u==Qmask[next]?v:0),
             minus^rowpar^pc((u-1)&used));
    }
}
void graph(){
    int period=n;
    for(int i=1;i<n;i++)if((Q[i]-i+n)%n==shift0){
        int j=1;
        while(j<n && (Q[(i+j)%n]-i+n)%n==Q[j])++j;
        if(j<n && (Q[(i+j)%n]-i+n)%n<Q[j])return;
        if(j==n){period=i;break;}
    }
    canonical++; allgraphs+=period;
    mutual=0;
    for(int i=0;i<n;i++){
        Qmask[i]=bit(Q[i]);cols[i]=bit(i)|Pmask[i]|Qmask[i];
        if(Q[(i+1)%n]==i)mutual|=bit(i);
    }
    for(int d=2;d<n;d++)TT[d].clear();
    memset(bal,0,sizeof bal);
    ways(F,0,0,0,0);
    inspect();
}
inline bool shortloop(const int* arr,int j,int r){
    while(j<r) j=arr[j];
    return j==r;
}
void visit(int i,int avail){
    if(i==n){graph();return;}
    for(int s=avail;s;s&=s-1){
        int j=idx(s);
        int shift=(j-i+n)%n;
        if(shift<shift0)continue;
        int k=(j==0?n-1:j-1);
        if(i+1<n && (shortloop(Q,j,i)||shortloop(R,k,i)))continue;
        Q[i]=j;R[i]=k;
        visit(i+1,avail^bit(j));
    }
}

bool cycle(const int* r){
    int x=0;
    for(int i=1;i<n;i++){
        x=r[x];
        if(!x)return false;
    }
    return true;
}
void other(bool rot) {
    for(int i=0;i<n;i++){
        R[i]=(Q[i]+n-1)%n;
        if(i==Q[i]||i==R[i])return;
    }
    if(!cycle(R)||!cycle(Q))return;
    shift0=rot?Q[0]:-1;
    if(rot)for(int i=1;i<n;i++)if((Q[i]+n-i)%n<shift0)return;
    graph();
}
int ord[N],phi[N];
void mirror(int k,int mask){
    if(!mask){
        for(int i=0;i<n;i++)Q[ord[i]]=ord[(i+1)%n];
        other(false);return;
    }
    for(int t=mask;t;t&=t-1){
        int i=idx(t);
        ord[k]=i;ord[n-k]=n-i;
        mirror(k+1,mask^bit(i)^bit(n-i));
    }
}
void interchange(int mask){
    if(!mask){
        for(int i=0;i<n;i++)Q[i]=phi[(phi[i]+1)%n];
        other(false);return;
    }
    int i=idx(mask);
    for(int t=mask^(1<<i);t;t&=t-1){
        int j=idx(t);
        phi[i]=j;phi[j]=i;
        interchange(mask^bit(i)^bit(j));
    }
}
void periodic(int w,int i,int freebits){
    if(i==w){other(true);return;}
    for(int t=freebits;t;t&=t-1){
        int j=idx(t);
        if(w>1&&(j==i||j==(i+1)%w))continue;
        for(int b=j;b<n;b+=w){
            for(int u=i;u<n;u+=w)Q[u]=(b+u-i)%n;
            periodic(w,i+1,freebits^bit(j));
        }
    }
}
int main(int ac,char**av){
    if(ac<2)return 1;
    n=atoi(av[1]);
    string mode=ac>2?av[2]:"all";
    print_extra=mode=="extra";
    if(n>=N || n%2==0 || n<3)return 1;
    F=bit(n)-1;
    auto start=chrono::steady_clock::now();
    for(int i=0;i<n;i++)Pmask[i]=bit((i+1)%n);
    if(mode=="mirror") mirror(1,F^1);
    else if(mode=="swap") interchange(F^1);
    else if(mode=="periodic"){
        int w=ac>3?atoi(av[3]):1;
        if(w<1||n%w)return 1;
        periodic(w,0,bit(w)-1);
    }
    else for(shift0=2;shift0<n;shift0++){
        Q[0]=shift0;R[0]=shift0-1;
        visit(1,F^bit(shift0));
    }
    cerr<<mode<<" m "<<n<<" graphs "<<canonical<<" all "<<(shift0==-1?canonical:allgraphs)<<" T "<<pmct<<" time "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";
    for(int d=2;d<n;d++){
        cerr<<d;
        for(int i=0;i<7;i++)cerr<<" "<<ct[d][i];
        cerr<<"\n";
    }
}
