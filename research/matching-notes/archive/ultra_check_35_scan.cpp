// Enumerate possible counterexamples with a shortest chord at 0. Anchored dihedral reduction.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <cstdint>
#include <iostream>
using namespace std;
using U=uint32_t;
using Count=unsigned long long;
int n,N,d,p[32],to[2][32],col[32];
U full,can[32];
Count hamiltonian,canonical,noCut,uniqueCount,indec,profiles[32];
int ord(int x){return __builtin_ctz(x);}
int card(U x){return __builtin_popcount(x);}
int mod(int x){return x<0?x+N:x>=N?x-N:x;}
bool representative(){
    // Compare the vector of clockwise lengths to each equal shortest anchor, in both directions.
    for(int i=0;i<N;i++)if(mod(p[i]-i)==d){
        for(int s:{1,-1}){
            if(i==0&&s==1)continue;
            int t=s==1?i:mod(i+d);
            for(int j=1;j<N;j++){
                t=mod(t+s);
                int x=mod(s*(p[t]-t)),y=mod(p[j]-j);
                if(x<y)return false;
                if(x>y)break;
            }
        }
    }
    return true;
}
bool cut(){
    for(int i=0;i<N;i++){
        int crossing=0;
        for(int l=1;l<=n;l++){
            int j=mod(i+l-1);
            crossing+=mod(p[j]-i)<l?-1:1;
            if(l>=3&&(l&1)&&crossing==1)return true;
        }
    }
    return false;
}
// Fix incoming edge at 0 to 1, outgoing to 2, chord color to 3.
// Count up to two complete proper colorings. The first is always supplied by D and M.
int count3(int i,int prev,int cap){
    while(i<N&&p[i]<i){
        int c=col[p[i]];
        if(c==prev)return 0;
        prev^=c;
        i++;
    }
    if(i==N)return prev==1;
    int a=prev==1?2:1,b=prev^a;
    col[i]=a;
    int r=count3(i+1,b,cap);
    if(r==cap)return r;
    col[i]=b;
    return r+count3(i+1,a,cap-r);
}
U epmask[32],at[1<<15];
bool good(U P){
    int parity=ord(P)&1;
    while(P){
        if((ord(P)&1)!=parity)return false;
        parity^=1;
        P&=P-1;
    }
    return true;
}
int minParts[1<<15];
int part(U R){
    if(minParts[R]>=0)return minParts[R];
    int best=n+1;
    U j=R&-R;
    for(U T=R;T;T=(T-1)&R){
        if((T&j)&&T!=(1u<<n)-1&&good(at[T]))best=min(best,1+part(R^T));
    }
    return minParts[R]=best;
}
void inspect(){
    hamiltonian++;
    if(!representative())return;
    canonical++;
    if(cut())return;
    noCut++;
    col[0]=3;
    if(count3(1,2,2)>1)return;
    uniqueCount++;
    int m=0;
    for(int i=0;i<N;i++)if(i<p[i])epmask[m++]=(1u<<i)|(1u<<p[i]);
    for(U S=1;S<(1u<<n);S++){
        at[S]=at[S&(S-1)]|epmask[ord(S)];
        minParts[S]=-1;
    }
    int k=part((1u<<n)-1);
    if(k>n)indec++;
    profiles[k]++;
    if(profiles[k]<=2){
        cout<<" n="<<n<<" minGroups="<<(k<=n?k:0)<<" M=";
        for(int i=0;i<N;i++)if(i<p[i])cout<<i<<'-'<<p[i]<<' ';
        cout<<endl;
    }
}
void rec(U V){
    int a=ord(V);
    if(card(V)==2){
        int b=31-__builtin_clz(V);
        if(can[a]>>b&1){p[a]=b;p[b]=a;inspect();}
        return;
    }
    // For each of the two base matchings the open ends of each path are paired.
    int x=to[0][a],y=to[1][a];
    U options=V&can[a]&~((1u<<x)|(1u<<y));
    for(;options;options&=options-1){
        int b=ord(options);
        int z=to[0][b],w=to[1][b];
        p[a]=b;p[b]=a;
        to[0][x]=z;to[0][z]=x;to[1][y]=w;to[1][w]=y;
        rec(V^(1u<<a)^(1u<<b));
        to[0][x]=a;to[0][z]=b;to[1][y]=a;to[1][w]=b;
    }
}
int main(int argc,char**argv){
    if(argc!=3)return 2;
    for(n=atoi(argv[1]);n<=atoi(argv[2]);n++){
        assert(n>=3&&n<=15);
        N=2*n;full=(1u<<N)-1;
        hamiltonian=canonical=noCut=uniqueCount=indec=0;
        fill(profiles,profiles+32,0);
        for(d=3;d<=n;d++){
            for(int i=0;i<N;i++){
                to[0][i]=i^1;
                to[1][i]=mod(i+(i%2?1:-1));
                can[i]=0;
                for(int j=i+1;j<N;j++)if(min(j-i,N+i-j)>=d)can[i]|=1u<<j;
            }
            can[0]=1u<<d;
            rec(full);
        }
        cout<<"chords "<<n<<" anchored "<<hamiltonian<<" dihedral "<<canonical
            <<" cut-free "<<noCut<<" UE "<<uniqueCount<<" indecomposable "<<indec<<endl;
    }
}
