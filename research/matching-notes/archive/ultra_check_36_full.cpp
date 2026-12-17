// Arbitrary colours, arbitrary chord pairings. Compare the interval test to exact cover.
// Only quotient the COLOUR WORD by the dihedral group and simultaneous colour reversal.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using U=unsigned;
using Count=uint64_t;
constexpr int MAX=7;
int n,N,baseruns,orbit,other;
U full,allc,positive,edge[MAX],sub[1<<MAX],mate[2*MAX];
bool alt[1<<(2*MAX)],feasible[1<<MAX];
Count words,raw,instances,success,unpart,peel,tests,unbalanced,cut0,cut1,checkI;
vector<U> intervals;
int pop(U M){return __builtin_popcount(M);}
int low(U M){return __builtin_ctz(M);}
void report(const char* label){
    cerr<<label<<" n="<<n<<" colours=";
    for(int j=0;j<N;j++)cerr<<((positive>>j&1)?'+':'-');
    for(int j=0;j<n;j++)cerr<<' '<<low(edge[j])<<'-'<<low(edge[j]&(edge[j]-1));
    cerr<<endl;
    exit(1);
}
void examine(){
    instances++;raw+=orbit;
    // exact cover from chord sets. Tests use cyclic colour transitions only.
    bool another=false;
    for(U S=1;S<=allc;S++){
        sub[S]=sub[S&(S-1)] | edge[low(S)];
        feasible[S]=alt[sub[S]];
        if(!feasible[S]||S==allc){
            U anchor=S&-S;
            for(U G=(S-1)&S;G;G=(G-1)&S){
                if((G&anchor)&&alt[sub[G]]&&feasible[S^G]){
                    feasible[S]=true;
                    if(S==allc)another=true;
                    break;
                }
            }
        }
    }
    // Evaluate all cyclic intervals, including all lengths up to the full set.
    bool ok=true,split=false,one=false,zero=false;
    for(int start=0;start<N;start++){
        U seen=0;
        int m=0,plus=0;
        for(int len=1;len<=N;len++){
            int j=start+len-1;if(j>=N)j-=N;
            m+=(seen>>mate[j])&1;
            seen|=1u<<j;
            plus+=(positive>>j)&1;
            int left=plus-m,right=len-plus-m;
            if(left<0||right<0){ok=false;break;}
            if((left==0||right==0)&&m>0&&n-len+m>0){
                split=true;
                zero|=(len-2*m==0);
                one|=(len-2*m==1);
            }
        }
        if(!ok)break;
    }
    if(feasible[allc]!=ok)report("criterion");
    if(!ok)return;
    success+=orbit;
    if(!another)unpart+=orbit;
    if(zero)cut0+=orbit;
    if(one)cut1+=orbit;
    if(baseruns==N&&n>2&&!another){
        checkI+=orbit;
        if(!one||zero)report("claim I");
    }
    if(!split){
        peel+=orbit;
        int candidates=0;
        for(U G=1;G<=allc;G++)if(pop(G)<=2 && alt[sub[G]]){
            if(pop(G)==2 && pop(edge[low(G)]&positive)==1)continue;
            candidates++;
            if(!feasible[allc^G])report("peeling");
            tests+=orbit;
        }
        if(!candidates)report("no peel candidate");
    }
    if(baseruns<=4){
        for(U S=1;S<=allc;S++)if(alt[sub[S]] && pop(S)>2)report("base size");
        for(int i=0;i<n;i++)for(int j=0;j<n;j++)
            if((edge[i]&positive)==edge[i]&&!(edge[j]&positive)&&!alt[edge[i]|edge[j]])report("base pair");
    }
}
void pairings(U unused,int i){
    if(!unused){examine();return;}
    U a=unused&-unused;
    for(U rest=unused^a;rest;rest&=rest-1){
        U b=rest&-rest;
        mate[low(a)]=low(b);mate[low(b)]=low(a);
        edge[i]=a|b;
        pairings(unused^a^b,i+1);
    }
}
void run(){
    N=2*n;full=(1u<<N)-1;allc=(1u<<n)-1;
    words=raw=instances=success=unpart=peel=tests=unbalanced=cut0=cut1=checkI=0;
    feasible[0]=true;
    Count pairs=1;
    for(int j=1;j<N;j+=2)pairs*=j;
    for(positive=0;positive<=full;positive++){
        if(pop(positive)!=n){
            // Full interval rules it out. No union of balanced groups can yield this word.
            unbalanced+=pairs;continue;
        }
        vector<U> v;
        for(int s:{1,-1})for(int shift=0;shift<N;shift++){
            U w=0;
            for(int i=0;i<N;i++)if((positive>>i)&1)w|=1u<<((s*i+shift+N)%N);
            v.push_back(w);v.push_back(w^full);
        }
        sort(v.begin(),v.end());
        if(positive!=v.front())continue;
        orbit=unique(v.begin(),v.end())-v.begin();words++;
        for(U S=1;S<=full;S++){
            int last=31-__builtin_clz(S),changes=0;
            for(U R=S;R;R&=R-1){
                int next=low(R);
                changes+=((positive>>last)^(positive>>next))&1;
                last=next;
            }
            alt[S]=(changes==pop(S));
            if(S==full)baseruns=changes;
        }
        pairings(full,0);
    }
    assert(unbalanced+raw==pairs*(1u<<N));
    cout<<n<<" "<<words<<" "<<instances<<" "<<raw<<" "<<success<<" "<<unpart
        <<" "<<peel<<" "<<tests<<" "<<checkI<<" "<<unbalanced<<endl;
}
int main(int argc,char** argv){
    int stop=argc==2?atoi(argv[1]):MAX;
    assert(1<=stop&&stop<=MAX);
    cout<<"n words checked balanced feasible only_one_group no_split peel_tests I_instances unbalanced"<<endl;
    for(n=1;n<=stop;n++)run();
}
