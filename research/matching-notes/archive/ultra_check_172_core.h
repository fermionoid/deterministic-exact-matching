#define NODRIVER
#include "ultra_check_172_flows.cpp"
#include <cmath>
#include <iomanip>
struct Feas {
    vector<vector<pair<int,long double>>> a;
    int M;
    vector<long double>b;
    Feas(int M):M(M),b(M){}
    vector<pair<int,long double>> sol; vector<long double> dual;
    int solve(){
        int N=a.size();
        vector<vector<long double>>T(M+1,vector<long double>(M+1));
        vector<int>B(M);
        for(int i=0;i<M;i++){
            T[i][i]=1;T[i][M]=b[i]; B[i]=N+i;
            T[M][i]=1;T[M][M]+=b[i];
        }
        long double eps=1e-10L;
        vector<long double>d(M+1);
        for(int iter=0;iter<2500;iter++){
            if(T[M][M]<eps){
                for(int i=0;i<M;i++)if(B[i]<N&&T[i][M]>eps)
                    sol.emplace_back(B[i],T[i][M]);
                vector<long double> check(M);
                for(auto [j,z]:sol)for(auto [i,t]:a[j])check[i]+=z*t;
                for(int i=0;i<M;i++)if(abs(check[i]-b[i])>eps)return -1;
                return 1;
            }
            int s=-1;
            long double best=eps;
            for(int j=0;j<N;j++){
                long double c=0;
                for(auto [i,t]:a[j])c+=t*T[M][i];
                if(c>best){s=j;best=c;}
            }
            for(int j=0;j<M;j++)if(T[M][j]-1>best){s=N+j;best=T[M][j]-1;}
            if(s<0){dual=T[M];return 0;}
            for(int i=0;i<M;i++){
                if(s>=N)d[i]=T[i][s-N];
                else{
                    d[i]=0;for(auto [j,t]:a[s])d[i]+=t*T[i][j];
                }
            }
            d[M]=best;
            int r=-1;
            for(int i=0;i<M;i++)if(d[i]>eps){
                if(r<0){r=i;continue;}
                for(int z=M;z>=0;z--){
                    long double dv=T[i][z]*d[r]-T[r][z]*d[i];
                    if(abs(dv)>eps*(1+abs(T[i][z]*d[r])+abs(T[r][z]*d[i]))){if(dv<0)r=i;break;}
                }
            }
            if(r<0)return -1;
            B[r]=s;
            for(long double&x:T[r])x/=d[r];
            for(int i=0;i<=M;i++)if(i!=r&&abs(d[i])>1e-12){
                for(int j=0;j<=M;j++)T[i][j]-=d[i]*T[r][j];
            }
        }
        return -1;
    }
};
