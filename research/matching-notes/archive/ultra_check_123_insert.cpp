// Insert two new labels independently into two old cycles, the first natural,
// the other of step two (D0=3k-4). Return a four-bit mask by new-label usage.
#include <cassert>
#include <cstdint>
#include <iostream>
#include <array>
#include <algorithm>
#include <vector>
using namespace std;
using U=uint64_t;
using R=array<U,8>;
inline int zero(int i){return ((i^4)&4)|((i&1)<<1)|(((i>>1)&1)^1);}
inline void fix(R& f,int b,bool chosen){
    for(int s=0;s<8;++s)if(s&b){
        if(chosen)f[s]=0;
        else swap(f[s],f[s^b]);
    }
}
inline void step(R &f){
    R y;
    for(int i=0;i<8;++i)y[zero(i)]=f[i];
    y[0]|=f[0]<<1;
    y[2]|=f[1]<<1;
    f=y;
}
int test(int k,int j,int u,int v,bool rev){
    int h=3*k-4,z=0;
    for(int pat=0;pat<4;++pat){
        int need=k-__builtin_popcount(pat);
        for(int start=0;start<8;++start){
            if((start&4)&&(pat&1))continue;
            R f={};f[start]=1;
            for(int i=0;i<h;++i){
                if(i==0)fix(f,4,pat&1);
                if(i==j)fix(f,4,pat&2);
                if(i==u)fix(f,2,pat&(rev?2:1));
                if(i==v)fix(f,2,pat&(rev?1:2));
                step(f);
            }
            if((f[start]>>need)&1){z|=1<<pat;break;}
        }
    }
    return z;
}
int brute(int k,int j,int u,int v,bool rev){
    int h=3*k-4;
    vector<int>a,b;
    for(int i=0;i<h;++i){
        if(!i)a.push_back(h);
        if(i==j)a.push_back(h+1);
        a.push_back(i);
        int x=2*i%h;
        if(x==u)b.push_back(h+rev);
        if(x==v)b.push_back(h+(!rev));
        b.push_back(x);
    }
    auto ok=[](const vector<int>& p,int t){
        int prev=-1;
        for(int i=0;i<int(p.size());++i)if((t>>p[i])&1){
            if(prev>=0&&!((i-prev)&1))return false;
            prev=i;
        }
        return true;
    };
    int z=0;
    for(int t=0;t<1<<(h+2);++t)
        if(__builtin_popcount(t)==k&&ok(a,t)&&ok(b,t))z|=1<<(t>>h);
    return z;
}
int main(int argc,char**argv){
    int maxk=argc>1?atoi(argv[1]):23;
    assert(maxk<=63);
    long long total=0;
    for(int k=3;k<=maxk;k+=2){
        int h=3*k-4;
        vector<int> hist(16);
        for(int j=0;j<h;++j)for(int u=0;u<h;++u)for(int v=0;v<h;++v)
         for(int rev=0;rev<=int(u==v);++rev){
            int z=test(k,j,u,v,rev);
            if(k<=5)assert(brute(k,j,u,v,rev)==z);
            if(!z){cout<<"NO "<<k<<" "<<j<<" "<<u<<" "<<v<<" "<<rev<<endl;return 1;}
            if(z==10 && k<=11)cout<<"x forced "<<k<<" "<<j<<" "<<u<<" "<<v<<" "<<rev<<endl;
            ++hist[z];++total;
         }
        cout<<"k "<<k<<" cumulative "<<total<<" masks";
        for(int t=0;t<16;++t)if(hist[t])cout<<" "<<t<<"="<<hist[t];
        cout<<endl;
    }
}

