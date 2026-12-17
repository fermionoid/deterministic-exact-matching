// Finite field nonzero certificates via circulant traces.
// clang++ -std=c++17 -O3 ultra_check_135_sieve.cpp -o ultra_check_135_sieve
#include <algorithm>
#include <cstdlib>
#include <cstdint>
#include <cassert>
#include <numeric>
#include <iostream>
#include <vector>
using namespace std;
using ll=long long;
constexpr int MOD=1000003;
static inline int norm(ll x){x%=MOD;return x<0?x+MOD:x;}
using V=vector<int>;
V mul(const V &a,const V &b){
    int m=a.size()-1;
    V c(m+1);
    for(int j=0;j<=m;++j) {
        ll z=0;for(int i=0;i<=j;i++)z+=ll(a[i])*b[j-i];
        c[j]=norm(z);
    }
    return c;
}
int main(int argc,char**argv) {
    int N=(argc>1?atoi(argv[1]):501);
    assert(N>=3&&N<=5001);
    V inv(N+1);inv[1]=1;
    for(int j=2;j<=N;j++)inv[j]=norm(-ll(MOD/j)*inv[MOD%j]);
    ll reps=0,all=0,t0=0,t1=0,t3=0,nfail=0;
    for(int n=3;n<=N;n+=2){
        int m=n/2;
        for(int s=1;s<=m;s++){
            if(gcd(n,s)>1)continue;
            int u=1;while((s*u)%n!=1)++u;
            if(s>min(u,n-u))continue;
            ++reps;
            int g=n;
            for(int b=1;b<=g;b+=2){
                int a=b*s%n;if(a%2==0)a=n-a;
                g=min(g,max(a,b));
            }
            // w_t(r) = (AB)^t_{0r}; use +/- symmetry in r.
            // Store the initial half and reflect the rest as needed.
            vector<V> w(m+1,V(n));
            w[0][0]=1;
            V P(m+1),base(m+1);
            P[0]=base[0]=1;
            V todo;
            for(int t=1;t<=m;t++){
                const V& a=w[t-1];V& c=w[t];
                for(int i=0;i<=m;i++){
                    int l=i-s;if(l<0)l+=n;
                    int h=i+s;
                    int x=a[l==0?n-1:l-1]+a[h==n-1?0:h+1]
                         -a[l==n-1?0:l+1]-a[h-1];
                    if(x<0)x+=2*MOD;if(x>=MOD)x-=MOD;
                    c[i]=x;
                }
                for(int i=1;i<=m;i++)c[n-i]=c[i];
                base[t]=c[0];
                ll acc=0;
                for(int j=1;j<=t;j++)acc+=ll(P[t-j])*base[j];
                P[t]=norm(-ll(norm(acc))*n*inv[2*t]);
            }
            for(int d=0;d<=m;d++){
                if(d%2 && d<g){assert(P[d]==0);continue;}
                ++all;
                if(P[d]==0)todo.push_back(d);
            }
            if(todo.empty())continue;
            t0+=todo.size();
            V b2=mul(base,base);
            auto check=[&](int r){
                V z(m+1),a(m+1),b(m+1);
                for(int t=0;t<=m;t++){
                    auto& c=w[t];
                    z[t]=c[r];a[t]=c[(r+n-1)%n]-c[(r+1)%n];
                    b[t]=c[(r+n-s)%n]-c[(r+s)%n];
                }
                V v=mul(a,b),zz=mul(z,z);
                for(int j=0;j<=m;j++)zz[j]=norm(b2[j]-zz[j]+(j?v[j-1]:0));
                V h=mul(P,zz);
                V left;
                for(int t:todo)if(h[t]==0)left.push_back(t);
                todo=left;
            };
            check(1);t1+=todo.size();
            for(int d:todo)cout<<"P,r1 zero mod p "<<n<<" "<<s<<" "<<d<<" k "<<n-2*d<<endl;
            if(todo.empty())continue;
            if(m>=3)check(3);t3+=todo.size();
            if(todo.empty())continue;
            for(int r=2;r<=m&&!todo.empty();r++)if(r!=3)check(r);
            for(int d:todo){
                cout<<"needs exact check "<<n<<" "<<s<<" "<<g<<" "<<d<<endl;++nfail;
            }
        }
        if(n%100==1||n>=N-1)
            cout<<n<<" reps predicted Pzero also_r1 also_r3 also_all "<<reps<<" "<<all<<" "<<t0<<" "<<t1<<" "<<t3<<" "<<nfail<<endl;
    }
}

