// Extend the seven-chord near miss and grow many sibling groups at two hubs.
// Test these thirteen-chord shapes only, relying on the n<=12 exclusion.
#define ULTRA_NO_FAST_MAIN
#include "ultra_check_42_fast.cpp"
#include <random>
Vec add_leaf(const Vec& X,int a){
    auto move=[a](int t){return t+(t>=a)+(t>a);};
    Vec T(X.size()+2);
    T[a]=a+2;T[a+2]=a;
    for(int t=0;t<int(X.size());t++)T[move(t)]=move(X[t]);
    return T;
}
int main(){
    int n=13;
    altIndex.assign(bit(2*n),0);
    for(int s=0;s<2*n;s++)buildAlternators(n,s,s,bit(s));
    set<Vec> cases;
    mt19937 rng(240134);
    Vec seed={2,5,0,13,11,1,10,9,12,7,6,4,8,3};
    for(int i=0;i<6000;i++){
        Vec X=i%2?seed:Vec{1,0};
        while(X.size()<26){
            int a=rng()%X.size();
            if(i%3==0){
                // Favor high-degree hubs for many local exceptions.
                int high=0;
                for(int s=0;s<3;s++){
                    int u=rng()%X.size(),v=X[u],deg=0;
                    if(u>v)swap(u,v);
                    for(int j=u+1;j<v;j++)deg+=X[j]<u||X[j]>v;
                    if(deg>high){a=rng()%2?u:v;high=deg;}
                }
            }
            X=add_leaf(X,a);
        }
        cases.insert(canon(X));
    }
    for(int b=0;b<=11;b++)for(int c=0;c<=11-b;c++)for(int d=0;d<=11-b-c;d++){
        int w=11-b-c-d;
        Vec T={2,3,0,1};
        for(int t:{b,c,d,w}){
            for(int i=0;i<t;i++)T=add_leaf(T,i);
            int r=2*t+1,m=T.size();
            Vec Y(m);
            for(int i=0;i<m;i++)Y[i]=(T[(i+r)%m]+m-r)%m;
            T=Y;
        }
        assert(T.size()==26);
        cases.insert(canon(T));
    }
    long long checked=0,holes=0;
    int done=0;
    for(auto& X:cases){
        Filter F(X,15,0,10000,1);
        F.fast(0);
        checked+=F.tried;holes+=F.holes;
        if(F.dead)break;
        if(++done%500==0)cerr<<"tested "<<done<<" configurations "<<checked<<endl;
    }
    cerr<<"13-chord sample "<<done<<" of "<<cases.size()<<" configurations "<<checked<<" holes "<<holes<<endl;
}
