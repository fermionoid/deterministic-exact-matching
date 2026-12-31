// Optional accelerator. Every negative result includes a checked positive dependence.
#include <vector>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstring>
using namespace std;
using Z=int64_t;
using W=__int128;
extern "C" int strict(int m,int d,const Z *H,Z*ans) {
    // Returns 0 for impossible, 1 for feasible. Others ask caller for an unbounded-integer retry.
    int w=2*d+1, h=m+2, t=w+1;
    vector<Z> C(h*t);
    auto row=[&](int i){return C.data()+i*t;};
    vector<int>N(w),B(h);
    for(int j=0;j<w;++j)N[j]=j;
    for(int i=0;i<h;++i){
        B[i]=i+w;
        Z*r=row(i);
        if(i<m)for(int j=0;j<d;++j)r[j]=-(r[j+d]=H[i*d+j]);
        r[w-1]=i==h-1?-1:1;
    }
    row(m)[w]=1;
    Z den=1;
    Z*obj=row(m+1);
    for(int round=0;round<5000;++round) {
        if(obj[w]>0){
            fill(ans,ans+d,0);
            for(int i=0;i<=m;++i){
                int j=B[i];
                if(j<2*d)ans[j%d]+=(j<d?1:-1)*row(i)[w];
            }
            for(int i=0;i<m;++i){
                W sum=0;
                for(int j=0;j<d;++j)sum+=W(ans[j])*H[i*d+j];
                if(sum<=0)return -1;
            }
            return 1;
        }
        int e=-1;
        for(int j=0;j<w;++j)if(obj[j]<0 && (e<0 || N[j]<N[e]))e=j;
        if(e<0){
            vector<W> v(d,0);
            bool any=false;
            for(int j=0;j<w;++j)if(N[j]>=w && N[j]<w+m && obj[j]>0){
                any=true;
                for(int a=0;a<d;++a)v[a]+=W(obj[j])*H[(N[j]-w)*d+a];
            }
            if(!any || any_of(v.begin(),v.end(),[](W x){return x!=0;}))return -1;
            return 0;
        }
        int u=-1;
        for(int i=0;i<=m;++i)if(row(i)[e]>0){
            if(u<0)u=i;
            else{
                W diff=W(row(i)[w])*row(u)[e]-W(row(u)[w])*row(i)[e];
                if(diff<0 || (diff==0&&B[i]<B[u]))u=i;
            }
        }
        if(u<0)return -1;
        Z*r=row(u),p=r[e];
        for(int i=0;i<h;++i)if(i!=u){
            Z*z=row(i),c=z[e];
            if(!c && p==den)continue;
            for(int j=0;j<t;++j){
                // All entries are bounded by 2^30, the product difference fits int64_t.
                Z a=(z[j]*p-c*r[j])/den;
                if(a<-(1LL<<30)||a>(1LL<<30))return -1;
                z[j]=a;
            }
            z[e]=-c;
        }
        r[e]=den;den=p;
        swap(B[u],N[e]);
    }
    return -1;
}
