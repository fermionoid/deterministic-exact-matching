// Independent high-coefficient sieve. Prime p=1 mod n gives the n distinct roots.
// C++17. 0< n <= 10001. Count a congruence class of slopes once, using +/- and inverse.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using U=uint64_t;
using I=uint32_t;
using V=vector<I>;
struct Eval {
  I p,n;
  U high;
  V inv;
  static bool prime(I a){
    if(a<2 || !(a%2))return a==2;
    for(I j=3;j*j<=a;j+=2)if(a%j==0)return false;
    return true;
  }
  I red(U x)const{
    U q=(__uint128_t(x)*high)>>64;
    U a=x-q*p;
    return a>=p?a-p:a;
  }
  I power(U a,int e)const{
    U b=1;
    for(;e;e>>=1,a=a*a%p)if(e&1)b=b*a%p;
    return b;
  }
  Eval(int D,I low):n(D),inv(n){
    for(p=1+((low-1)/n+1)*n;!prime(p);p+=n)assert(p<500000000);
    high=UINT64_MAX/p;
    I z=2;
    V e(n);
    for(I a=2;a<p;a++){
      z=power(a,(p-1)/n);
      e[0]=1;
      I j=1;
      for(;j<n;j++){e[j]=red(U(e[j-1])*z);if(e[j]==1)break;}
      if(j==n)break;
    }
    assert(e[n-1] && power(z,n)==1);
    for(I i=1;i<n;i++){
      I x=(p+e[i]-e[n-i])%p;
      assert(x);
      inv[i]=power(x,p-2);
      assert(red(U(x)*inv[i])==1);
    }
  }
  V run(int s,int h)const{
    V f(h+1);f[0]=1;
    int t=0;
    for(int j=1;j<=int(n/2);j++){
      t+=s;if(t>=int(n))t-=n;
      U a=p-red(U(inv[j])*inv[t]);
      for(int i=min(j,h);i>0;i--)f[i]=red(f[i]+a*f[i-1]);
    }
    return f;
  }
};
int main(int argc,char **argv){
  int maxN=argc>1?atoi(argv[1]):501;
  assert(maxN<=10001);
  int relax=argc>2?atoi(argv[2]):0;
  U slopes=0,cases=0,miss=0,twice=0,exceptions=0;
  for(int n=3;n<=maxN;n+=2){
    int m=n/2;
    Eval first(n,1000000);

    for(int s=1;s<=m;s++){
      if(gcd(s,n)!=1)continue;
      int a=1;while(s*a%n!=1)++a;
      if(s>min(a,n-a))continue;
      int g=n;
      for(int b=1;b<=g;b+=2){
         int x=s*b%n;
         g=min(g,max(b,x%2?x:n-x));
      }
      int hi=min(m-g,(g-3)/2); // h=(k-1)/2
      if(relax==1)hi=(g-3)/2;
      if(relax==2)hi=m-g;
      if(relax==3)hi=(g-3)/2;
      if(relax==4)hi=min(m-g,(g-3)/2);
      bool step_even=(relax==3 || relax==4);
      bool skip_prod=(relax==1 || relax==3);
      if((m-hi)%2==int(step_even))--hi;
      if(hi<=0 || (!skip_prod && 2*hi*g<n))continue;
      bool sym=s*s%n==n-1;
      if(sym && !step_even){
         for(int h=hi;h>0 && (skip_prod || 2*h*g>=n);h-=2)++exceptions;
         continue;
      }
      ++slopes;
      V f=first.run(s,hi);
      for(int h=hi;h>0 && (skip_prod || 2*h*g>=n);h-=2){
        ++cases;
        if(f[h])continue;
        ++miss;
        Eval other(n,first.p);
        if(other.run(s,h)[h])continue;
        ++twice;
        cout<<"CHECK n s g k d "<<n<<" "<<s<<" "<<g<<" "<<2*h+1<<" "<<m-h<<endl;
      }
    }
    if(n%500==1 || n>=maxN-1)
      cout<<"n reps nonsym-layers sym-layers first-zeros both-zeros "<<n<<" "<<slopes<<" "<<cases<<" "<<exceptions<<" "<<miss<<" "<<twice<<endl;
  }
}

