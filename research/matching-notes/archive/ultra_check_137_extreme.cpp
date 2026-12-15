// C++17. Noncrossing chords on the boundary of the disk cut along A.
#include <iostream>
#include <vector>
#include <algorithm>
#include <cassert>
#include <cstdlib>
using namespace std;
using U=unsigned int;
constexpr int K=18;
vector<U> words[K+1];
vector<unsigned char> ok[K+1];
void setup(int n){
    ok[n].resize(1<<n);
    for(U s=0;s<(1u<<(n-1));s++){
        U x=s;
        while(x){
            U l=x&-x;
            if(!(x&(l<<1)))break;
            x-=3*l;
        }
        if(!x){
            U w=s|(1u<<(n-1));
            words[n].push_back(w);
            ok[n][w]=1;
        }
    }
    sort(words[n].begin(),words[n].end(),[](U a,U b){return __builtin_popcount(a)<__builtin_popcount(b);});
}
int first(int n,const int *B,int cutoff){
    U end=1u<<B[n-1]; // B labels 0..n-1
    U pos[K];
    for(int i=0;i<n;++i)pos[B[i]]=1u<<i;
    for(U w:words[n]){
        if(!(w&end))continue;
        int d=__builtin_popcount(w);
        if(d>cutoff)break;
        U v=0;
        while(w){
            v|=pos[__builtin_ctz(w)];
            w&=w-1;
        }
        if(ok[n][v])return d;
    }
    return K+1;
}
int m,N,part[2*K+2],L[2*K+2],stack0[2*K+2];
long long counts[8];
void attack(const int *B,const int* arr){
    U ends=1u<<B[m-1],common=0,pos[K];
    for(int i=0;i<m;i++){
        pos[B[i]]=1u<<i;
        if(i && abs(B[i]-B[i-1])==1)common|=1u<<min(B[i],B[i-1]);
    }
    assert(common);
    int g=m-2,total=0; U firstsol=0;
    for(U w:words[m]){
        if(!(w&ends))continue;
        int d=__builtin_popcount(w);
        if(d>g)break;
        U v=0,u=w;
        while(u){
            v|=pos[__builtin_ctz(u)];
            u&=u-1;
        }
        if(!ok[m][v])continue;
        if(((w^(w>>1))&common)!=common)return;
        if(!total)firstsol=w;
        ++total;
        g=d;
    }
    if(!total)return;
    ++counts[1];
    if(m==2*g)++counts[2];
    bool safe=false;
    for(int i=1;i<m;i++){
        if(abs(B[i]-B[i-1])!=1)continue;
        int p=min(B[i],B[i-1]),T[K],k=0;
        for(int j=0;j<m;j++)if(i!=j && i-1!=j)T[k++]=B[j]-2*(B[j]>p);
        if(first(m-2,T,g)<=g)safe=true;
    }
    if(total>1)++counts[3];
    if(m>2*g)++counts[4];
    if(!safe)++counts[5];
    if((total>1 || m>2*g || !safe) && counts[6]++<6){
        cout<<"FAIL m g count safe "<<m<<" "<<g<<" "<<total<<" "<<safe<<" selected "<<firstsol<<" word";
        for(int j=0;j<m;j++)cout<<" "<<(arr[j]>m?arr[j]-N:arr[j]);cout<<endl;
    }
}
void visit(){
    // Unmatched tail paired to B's endpoint Y. Try all positions except O.
    for(int tail=1;tail<N;++tail){
        int arr[K],B[K],len=0;
        int z=0;
        while(z!=tail){
            int a=part[z-(z>tail)]; a+=(a>=tail);
            arr[len]=a;B[len++]=min(a,N-a)-1;
            z=N-a;
        }
        if(len!=m)continue;
        ++counts[0];
        attack(B,arr);
    }
}
void dyck(int i,int opened,int top){
    if(i==2*m){visit();return;}
    if(opened<m){
        stack0[top]=i;
        dyck(i+1,opened+1,top+1);
    }
    if(top){
        int l=stack0[top-1];
        part[l]=i;part[i]=l;
        dyck(i+1,opened,top-1);
        stack0[top-1]=l;
    }
}
int main(int argc,char **argv){
    int n=argc>1?atoi(argv[1]):12;
    assert(n<=K);
    for(m=1;m<=n;m++){
        N=2*m+1;setup(m);if(m<3)continue;
        fill(counts,counts+8,0);
        dyck(0,0,0);
        cout<<m;for(auto v:counts)cout<<" "<<v;cout<<endl;
    }
}
