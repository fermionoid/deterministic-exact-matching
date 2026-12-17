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
long long counts[5];
void visit(){
    // Unmatched tail paired to B's endpoint Y. Try all positions except O.
    for(int tail=1;tail<N;++tail){
        int arr[K],B[K],emp[K],t=0,len=0;
        int z=0;
        while(z!=tail){
            int a=part[z-(z>tail)]; a+=(a>=tail);
            if(z && abs(z-a)==1)emp[t++]=len-1;
            arr[len]=a;B[len++]=min(a,N-a)-1;
            z=N-a;
        }
        if(len!=m)continue;
        ++counts[0];
        if(!t){
            for(int i=0;i<m;++i)assert(B[i]==i);
            ++counts[1];
            continue;
        }
        int g=first(m,B,m-2);
        if(g>m-2)continue;
        ++counts[2];
        bool good=false;
        for(int u=0;u<t&&!good;++u){
            int i=emp[u],p=min(B[i],B[i+1]);
            int T[K],l=0;
            for(int a=0;a<m;++a)if(a!=i&&a!=i+1)T[l++]=B[a]-2*(B[a]>p);
            if(first(m-2,T,g)<=g)good=true;
        }
        if(good)++counts[3];
        else{
            ++counts[4];
            if(counts[4]<=5){
                cout<<"failure m,g "<<m<<" "<<g<<" entry";
                for(int i=0;i<m;++i)cout<<" "<<arr[i];cout<<endl;
            }
        }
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
        fill(counts,counts+5,0);
        dyck(0,0,0);
        cout<<m;for(auto v:counts)cout<<" "<<v;cout<<endl;
    }
}
