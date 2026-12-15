// Heuristic small-instance finder. A positive output is checked in exact integers.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <vector>
#include <numeric>
#include <set>
#include <array>
using namespace std;
using mask=unsigned long long;
int n,N,l,d,limit;
vector<mask> R,Q;
long long nodes;
struct Basis{
    mask piv[64]={};
    mask reduce(mask u){
        while(u){
            int j=63-__builtin_clzll(u);
            if(!piv[j])break;
            u^=piv[j];
        }
        return u;
    }
    bool add(mask u){
        if(!(u=reduce(u)))return true;
        if(u==1)return false;
        piv[63-__builtin_clzll(u)]=u;return true;
    }
    mask lex(){
        mask r=1;
        for(int j=1;j<d;j++)if(__builtin_parityll(r&piv[j]))r|=1ull<<j;
        return r;
    }
};
// Find homogeneous point A x >0: pivot on negative RHS of A x>=1.
// Initially free variables x; basic slack vars A*x-1 are rows.
bool lp(Basis& B,vector<double>& X){
    vector<array<double,64>> A;
    vector<int> col,row;
    for(int j=0;j<d;j++)col.push_back(j);
    auto push=[&](mask u,int minus,int s){
        array<double,64> a{};
        for(mask v=u;v;v&=v-1)a[__builtin_ctzll(v)]=s;
        a[0]-=minus*s;a[d]=-1;A.push_back(a);
        row.push_back(int(A.size())+d);
    };
    push(1,0,1);
    for(mask v:Q)push(v,1,-1);
    for(mask v:R)if(v>1)push(v,B.reduce(v)==1,1);
    int m=A.size();
    for(int step=0;step<400;step++){
        int r=-1;
        for(int i=0;i<m;i++)if(row[i]>=d&&A[i][d]<-1e-7&&(r<0||row[i]<row[r]))r=i;
        if(r<0){
            X.assign(d,0);
            for(int i=0;i<m;i++)if(row[i]<d)X[row[i]]=A[i][d];
            return true;
        }
        int h=-1;
        for(int j=0;j<d;j++)if((A[r][j]>1e-7||(col[j]<d&&A[r][j]<-1e-7))&&(h<0||col[j]<col[h]))h=j;
        if(h<0)return false;
        double inv=1.0/A[r][h];
        A[r][h]=-1;
        for(int j=0;j<=d;j++)A[r][j]*=-inv;
        for(int i=0;i<m;i++)if(i!=r&&abs(A[i][h])>1e-9){
            double k=A[i][h];A[i][h]=0;
            for(int j=0;j<=d;j++)A[i][j]+=k*A[r][j];
        }
        swap(col[h],row[r]);
    }
    return false;
}
bool solve(Basis B){
    if(++nodes>limit)return false;
    vector<double> C;
    if(!lp(B,C))return false;
    auto price=[&](mask x){double y=0;for(;x;x&=x-1)y+=C[__builtin_ctzll(x)];return y;};
    vector<pair<double,mask>> small;
    for(mask v:R)if(v>1&&price(v)<C[0]+1e-6)small.push_back({price(v),v});
    sort(small.begin(),small.end());
    Basis A=B;
    mask why[64]={};
    vector<mask> chosen;
    for(auto c:small){
        mask u=c.second,t=1ull<<chosen.size();
        while(u>1){
            int j=63-__builtin_clzll(u);
            if(!A.piv[j])break;
            u^=A.piv[j];t^=why[j];
        }
        if(!u)continue;
        if(u==1){
            chosen.push_back(c.second);
            for(;t;t&=t-1){
                mask v=chosen[__builtin_ctzll(t)];
                Basis Z=B;
                if(Z.add(v^1)&&solve(Z))return true;
                if(nodes>limit||!B.add(v))break;
            }
            return false;
        }
        int j=63-__builtin_clzll(u);
        A.piv[j]=u;why[j]=t;chosen.push_back(c.second);
    }
    printf("FOUND %llu",A.lex());
    for(double x:C)printf(" %.8g",x);
    printf("\n");fflush(stdout);
    return true;
}
int main(){
    while(scanf("%d%d%d",&n,&N,&limit)==3){
        R.resize(N);Q.clear();l=2*(n-1);d=n*l+1;
        for(mask &v:R)scanf("%llu",&v);
        Basis B;bool ok=true;
        for(int i=0;i<n;i++){
            mask v=(((1ull<<l)-1)<<(1+i*l))+(i<n-1);
            Q.push_back(v);ok&=B.add(v);
        }
        nodes=0;
        for(mask a:Q)for(mask b:Q)if(a!=b)for(mask v:R)if(!(v&~(a|b))&&(!((a&b)&1)||(v&1))&&binary_search(R.begin(),R.end(),a+b-v))ok&=B.add(v);
        if(ok)solve(B);
        printf("tried %d %d %lld\n",n,N,nodes);fflush(stdout);
    }
    return 0;

}
