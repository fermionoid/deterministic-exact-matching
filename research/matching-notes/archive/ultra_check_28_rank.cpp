// Finite linear-dependence test. Rows are specializations, columns matchings.
#include <vector>
#include <iostream>
#include <array>
#include <numeric>
#include <algorithm>
#include <random>
using namespace std;
using L=long long;
constexpr int P=1000000007;
int pw(L a,int b){L x=1;for(;b;b>>=1,a=a*a%P)if(b&1)x=x*a%P;return int(x);}
vector<vector<int>> cols;
void matching(int V,vector<int> cur,int n){
    if(!V){cols.push_back(cur);return;}
    int i=__builtin_ctz(V);
    V^=1<<i;
    for(int t=V;t;t&=t-1){
        int j=__builtin_ctz(t);
        cur.push_back(i*n+j);
        matching(V^(1<<j),cur,n);
        cur.pop_back();
    }
}
void run(int n,int variant){
    int v=variant==0?2*n:n;
    cols.clear();
    if(variant==0)matching((1<<v)-1,{},v);
    else{
        vector<int> y(n);iota(y.begin(),y.end(),0);
        do{vector<int> z;for(int i=0;i<n;i++)z.push_back(i*n+y[i]);cols.push_back(z);}
        while(next_permutation(y.begin(),y.end()));
    }
    int h=cols.size(),rank=0;
    vector<vector<int>> piv(h);
    mt19937 gen(12345);
    int points=0;
    while(rank<h&&points<h+20){
        L q=2+(gen()%(P-3)),s=gen()%P;
        vector<int> val(v*v),Z(v);
        bool ok=true;
        for(int i=0;i<v;i++)Z[i]=pw(q,variant==0?4*n*n*i+i*i:i);
        if(!variant){
            for(int i=0;i<v;i++)for(int j=i+1;j<v;j++){
                if(Z[i]==Z[j])ok=false;
                val[i*v+j]=pw(Z[i]+P-Z[j],P-2);
            }
        }else{
            for(int i=0;i<v;i++)for(int j=0;j<v;j++)val[i*v+j]=pw((Z[i]+s)%P,j);
        }
        if(!ok)continue;
        vector<int> a;
        for(auto& c:cols){
            L x=1;
            for(int j:c)x=x*val[j]%P;
            a.push_back(x);
        }
        points++;
        for(int i=0;i<h;i++)if(a[i]){
            if(piv[i].empty()){
                L inv=pw(a[i],P-2);
                for(int j=i;j<h;j++)a[j]=a[j]*inv%P;
                piv[i]=std::move(a);rank++;break;
            }
            L m=P-a[i];
            for(int j=i;j<h;j++)a[j]=(a[j]+m*piv[i][j])%P;
        }
    }
    if(variant&&h>rank&&h-rank<=20){
        int N=0;
        for(int z=1;z<(1<<(h-rank));z++){
            int t=z;
            vector<int> sol(h);bool ok=true;
            for(int i=h-1;i>=0;i--){
                int sgn=1;
                for(int k=0;k<n;k++)for(int l=0;l<k;l++)
                    if(cols[i][k]%n<cols[i][l]%n)sgn=P-sgn;
                if(piv[i].empty()){sol[i]=(t&1)?sgn:0;t>>=1;continue;}
                L x=0;
                for(int j=i+1;j<h;j++)if(sol[j])x+=sol[j]==1?P-piv[i][j]:piv[i][j];
                sol[i]=x%P;
                if(sol[i]&&sol[i]!=sgn){ok=false;break;}
            }
            if(ok){
                N++;
                if(N<=5){
                    cout<<"support ";
                    for(int i=0;i<h;i++)if(sol[i]){for(int c:cols[i])cout<<c%n;cout<<" ";}
                    cout<<endl;
                }
            }
        }
        cout<<"possible signed supports "<<N<<endl;
    }
    cout<<(variant?"geometric":"unique gaps")<<" n "<<n<<" columns "<<h<<" points "<<points<<" rank "<<rank<<endl;
}
int main(){
    for(int n=2;n<=5;n++)run(n,0);
    for(int n=2;n<=6;n++)run(n,1);
}
