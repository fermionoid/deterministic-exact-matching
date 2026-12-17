#include <vector>
#include <cmath>
#include <algorithm>
#include <cstdint>
using namespace std;
using U=uint64_t;
// Phase I with free variables represented as the difference of nonnegatives.
// Rows z>=0 (weight of matching), additional rows odd z>=cost(b)+1.
struct Feas {
  int m,n;
  vector<vector<double>> A;
  vector<int> B,N;
  static constexpr double eps=1e-8;
  Feas(int m,int n):m(m),n(n),A(m+1,vector<double>(n+2)),B(m),N(n+1){
    for(int j=0;j<n;++j)N[j]=j;
    for(int i=0;i<m;++i)B[i]=n+i,A[i][n]=-1;
    N[n]=-1;A[m][n]=1;
  }
  void pivot(int r,int s){
    auto &p=A[r];double t=1/p[s];p[s]=1;
    for(double &a:p)a*=t;
    for(int i=0;i<=m;++i)if(i!=r && abs(A[i][s])>eps){
      auto &q=A[i];double k=q[s];q[s]=0;
      for(int j=0;j<n+2;++j)q[j]-=k*p[j];
    }
    swap(B[r],N[s]);
  }
  int run(int d,double *x){
    int r=0;for(int i=1;i<m;++i)if(A[i][n+1]<A[r][n+1])r=i;
    if(A[r][n+1]<-eps)pivot(r,n);
    for(int cnt=0;;++cnt){
      if(cnt>2000)return -1;
      int s=-1;
      for(int j=0;j<=n;++j)if(A[m][j]<-eps && (s<0||(cnt<80?A[m][j]<A[m][s]-eps:N[j]<N[s])))s=j;
      if(s<0)break;
      r=-1;
      for(int i=0;i<m;++i)if(A[i][s]>eps){
        if(r<0)r=i;
        else {
          double v=A[i][n+1]/A[i][s]-A[r][n+1]/A[r][s];
          if(v < -eps || (abs(v)<eps && (cnt<80?A[i][s]>A[r][s]+eps:B[i]<B[r])))r=i;
        }
      }
      if(r<0)return -1;
      pivot(r,s);
    }
    if(A[m][n+1]<-eps)return 0;
    fill(x,x+d,0.0);
    for(int i=0;i<m;++i)if(B[i]>=0&&B[i]<n)x[B[i]%d]+=A[i][n+1]*(B[i]<d?1:-1);
    return 1;
  }
};
static bool par(U x){return __builtin_parityll(x);}
extern "C" int search(int d,int np,U *P,int nb,int *B,int nq,U *Q,int *ans,double *x){
 int loops=0;
 vector<U> hard;
 for(int k=0;k<nq;++k){
   U q=Q[k];int odd=0;
   for(int i=0;i<np;++i)odd+=par(q&P[i]);
   Feas a(np+nb*odd,d*2);
   int r=0;
   for(int i=0;i<np;++i){
     for(int b=-1;b<(par(q&P[i])?nb:0);++b){
       for(int j=0;j<d;++j){
         double v=(b==-1?0:B[d*b+j])-int((P[i]>>j)&1);
         a.A[r][j]=v;a.A[r][j+d]=-v;
       }
       a.A[r][2*d+1]=b==-1?0:-1;++r;
     }
   }
   int rc=a.run(d,x);
   if(rc==1){
     double target=0;
     for(int b=0;b<nb;++b){
       double v=0;for(int j=0;j<d;++j)v+=x[j]*B[d*b+j];
       target=max(target,v);
     }
     for(int i=0;i<np;++i){
       double v=0;for(int j=0;j<d;++j)if((P[i]>>j)&1)v+=x[j];
       if(!(v>= (par(q&P[i])?target+1:0)-1e-5))rc=-1;
     }
     if(rc==1){*ans=k;return 1;}
   }
   if(rc<0)++loops;
 }
 return -loops;
}
