// All blue simple bipartite graphs, fixed reference diagonal. No graph libs.
#include <algorithm>
#include <bitset>
#include <cassert>
#include <cmath>
#include <iostream>
#include <cstdint>
#include <vector>
using namespace std;
struct P { int mask,cycles; };
void run(int n){
    const int nn=n*(n-1), limit=1<<nn;
    int id[6][6]={}, next=0;
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j) id[i][j]=1<<next++;
    vector<P> ps;
    int p[6];for(int i=0;i<n;i++) p[i]=i;
    do{
        int mask=0,used=0,c=0;
        for(int i=0;i<n;i++){
            mask|=id[i][p[i]];
            if(!(used>>i&1)&&i!=p[i]){
                c++;int a=i;while(!(used>>a&1)){used|=1<<a;a=p[a];}
            }
        }
        ps.push_back({mask,c});
    }while(next_permutation(p,p+n));
    // t[u] = parity-sensitive support bits of permutations containing edge subset u.
    // For each degree use the GF(2) span of tests, evaluated on permutation IDs.
    using B=bitset<128>;
    vector<B> obs(nn);
    for(int z=0;z<ps.size();z++)for(int i=0;i<nn;i++)if(ps[z].mask>>i&1) obs[i].set(z);
    vector<B> pivot(ps.size()),basis; vector<int> deg;
    auto ins=[&](B w,int d){
        B a=w;
        for(int i=0;i<ps.size();i++)if(w[i]){
            if(pivot[i].any())w^=pivot[i];else{
                pivot[i]=w; basis.push_back(a); deg.push_back(d);
                return;
            }
        }
    };
    B all;
    for(int z=0;z<ps.size();z++)all.set(z);
    ins(all,0);
    for(int d=1;d<=n && basis.size()!=ps.size();d++){
        int end=basis.size();
        for(int l=0;l<end;l++)if(deg[l]==d-1)for(auto b:obs)ins(b&basis[l],d);
    }
    assert(basis.size()==ps.size());
    long long lt2=0,viol=0,loss=0;
    int gap=0,ex=0,hbest=0,jbest=0,sbest=0,minh[6][6]={};
    double best=0;
    for(int g=0;g<limit;g++){
        B ok=all;
        for(int rem=(limit-1)^g;rem;rem&=rem-1)ok&=~obs[__builtin_ctz(rem)];
        int h=ok.count(),j=-1,s=0;
        for(int l=0;l<basis.size();l++)if((ok&basis[l]).count()%2){j=deg[l];break;}
        for(int z=0;z<ps.size();z++)if(ok[z])s=max(s,ps[z].cycles);
        assert(j>=0&&h>=(1<<j));
        gap=max(gap,j-s);loss+=(j>s);
        if(!minh[j][s]||minh[j][s]>h)minh[j][s]=h;
        if(h<2<<j){
            lt2++;
            B live;
            for(int z=0;z<ps.size();z++)if(ok[z])live|=B(ps[z].mask);
            bool branch=false;
            for(int i=0;i<n;i++){
                int a=0,b=0;
                for(int t=0;t<n;t++){a+=(live.to_ulong()&id[i][t])!=0;b+=(live.to_ulong()&id[t][i])!=0;}
                branch|=max(a,b)>=2;
            }
            if(branch)assert(2*h==3*(1<<j)&&s>=j-1);
        }
        if(j>s){
            int rhs=1<<s;
            for(int k=s;k<j;k++)rhs*=3;
            viol+=h<rhs;
            assert(h>(1<<j));
            double C=(log2(h)-s)/(log2(h)-j);
            if(C>best){best=C;ex=g;hbest=h;jbest=j;sbest=s;}
        }
    }
    cout<<"n="<<n<<", graphs="<<limit<<", delta<2="<<lt2<<", j>s="<<loss<<", max gap="<<gap<<", viol3="<<viol<<", C="<<best<<", mask="<<ex<<", (h,j,s)="<<hbest<<","<<jbest<<","<<sbest<<endl;
    for(int i=0;i<=n;i++)for(int k=0;k<i;k++)if(minh[i][k])cout<<" min h for j="<<i<<" s="<<k<<": "<<minh[i][k]<<endl;
}
int main(){for(int n=1;n<=5;n++)run(n);}

