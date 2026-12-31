// Full permutation search. All sizes, small m. Coordinates are zero-based.
#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
struct S { int x,y,xx,yy,sign; };
int main(int argc,char**argv){
    int top=atoi(argv[1]),restrict=atoi(argv[2]);
    for(int m=2;m<=top;++m){
        vector<int>P(m);iota(P.begin(),P.end(),0);
        vector<vector<int>> parts(m+1);
        for(int v=0;v<(1<<m);++v)parts[__builtin_popcount(v)].push_back(v);
        int n=0,total=0;vector<int> has(m+1),hq(m+1);
        do{
            bool ok=true;
            if(restrict)for(int x=0;x<m;x++)if(P[x]==x||P[x]==x-1){ok=false;break;}
            if(!ok)continue;
            ++n;int pi[20]={};for(int i=0;i<m;i++)pi[i]=1<<P[i];
            int pass[20]={};
            for(int t=2;t<=m-2;t++){
                if(restrict&&t>m-4)continue;
                vector<S>D;
                int parity=0;
                for(int X:parts[t]){
                    int Y=0,sg=0,x=0,y=0,xx=0,yy=0;
                    for(int z=X;z;z&=z-1){
                        int i=__builtin_ctz(z),j=P[i];sg^=__builtin_parity(Y>>(j+1));
                        Y|=pi[i];x+=i;y+=j;xx+=i*i;yy+=j*j;
                    }
                    bool good=true;
                    for(int a=X,b=Y;a;b&=b-1){
                        int u=a&-a,v=b&-b;a&=a-1;
                        if(v<u||(a&&v>=(a&-a))){good=false;break;}
                    }
                    if(good){D.push_back({x,y,xx,yy,sg?-1:1});parity+=sg?-1:1;}
                }
                if(parity||D.empty())continue;
                bool all=true,quad=true;
                for(auto v:D){
                    int c=0,d=0;
                    for(auto w:D)if(v.x==w.x&&v.y==w.y){c+=w.sign;if(v.xx==w.xx&&v.yy==w.yy)d+=w.sign;}
                    if(c){all=false;break;}
                    if(d)quad=false;
                }
                if(all){
                    total++;
                    bool pr=!has[t]||(quad&&!hq[t]);has[t]++;hq[t]+=quad;
                    if(pr){cout<<"m t size quadratic pi "<<m<<" "<<t<<" "<<D.size()<<" "<<quad<<" :";for(int j:P)cout<<" "<<j+1;cout<<endl;}
                }
            }
        }while(next_permutation(P.begin(),P.end()));
        cout<<"m="<<m<<" checked="<<n<<" hits="<<total<<endl;
    }
}
