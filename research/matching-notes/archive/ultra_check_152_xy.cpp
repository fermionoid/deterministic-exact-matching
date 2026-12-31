#define main old_main
#include "ultra_check_142_lp.cpp"
#undef main
#include <random>
#include <string>
#include <iostream>
#include <map>
using namespace std;
struct Opt{
    int a,b,left,right;
    mask used;
};
struct Local{
    string name;
    int ports;
    vector<Opt> A;
    vector<int> chain;
};
int ord[10][16],dep[10],ci[32],SZ,slot[16],evals,success,pass;
int modes[10],edgebase[10],st[10],middle[10],K;
vector<Local> options;

void gen(int i,int first,int prev,mask T){
    if(i==n){if(first==prev)R.push_back(T|!prev);return;}
    auto& L=options[modes[i]];
    for(auto& opt:L.A){
        if(i&&opt.a!=prev)continue;
        if(i==n-1&&opt.b!=first)continue;
        bool ok=true;
        for(int j=0;j<K;j++){
            int u=ord[i][j];
            if(u>=i)continue;
            int x=opt.left>>(2*j)&3,y=st[u]>>(2*ci[i*4+u])&3;
            if(!((x==0&&y==0)||(x+y==3&&x*y==0)||(x==y&&(x==1||x==2)))){ok=false;break;}
        }
        if(!ok)continue;
        st[i]=opt.left;
        gen(i+1,!i?opt.a:first,opt.b,T|(opt.used<<edgebase[i]));
    }
}
bool test(){
    evals++;
    d=1;Q.clear();
    for(int i=0;i<n;i++){
        edgebase[i]=d;
        int h=options[modes[i]].ports;
        Q.push_back((((1ull<<h)-1)<<d)|1);
        d+=h;
    }
    R.clear();gen(0,0,0,0);
    sort(R.begin(),R.end());R.erase(unique(R.begin(),R.end()),R.end());
    N=R.size();Basis B;bool ok=true;
    for(auto a:Q){if(!binary_search(R.begin(),R.end(),a))abort();ok&=B.add(a);}
    for(mask a:Q)for(mask b:Q)if(a<b)for(mask v:R)
        if(!(v&~(a|b))&&(v&1)&&binary_search(R.begin(),R.end(),a+b-v))ok&=B.add(v);
    if(!ok)return false;
    ++pass;nodes=0;
    if(solve(B)){
        ++success;
        printf("physical %d %d %lld ",evals,N,nodes);
        for(int i=0;i<n;i++){for(int j=0;j<K;j++)printf("%d",ord[i][j]);printf("%s ",options[modes[i]].name.c_str());}
        puts("");fflush(stdout);return true;
    }
    return false;
}
void rec(int i,int m){
    if(i==n){test();return;}
    for(modes[i]=0;modes[i]<m;modes[i]++)rec(i+1,m);
}

int main(int argc,char**argv){
 n=4;K=n-1;limit=atoi(argv[1]);
 for(int rev=0;rev<8;rev++){
    Local L{string(1,'A'+rev),6,{},{}};
    for(int v=0;v<16;v++){
        int F=0;
        for(int j=0;j<3;j++)F|=((v>>j)&3)<<(2*j);
        L.A.push_back({1-(v&1),1-(v>>3),F,0,(mask)((v&1)*7+((v&14)<<2))});
    }
    for(int v=0;v<7;v++){
        int F=0;
        for(int j=0;j<3;j++){
            int in=(v>>((j+2)%3))&1,out=(v>>j)&1;
            if((rev>>j)&1)swap(in,out);
            F|=(in+2*out)<<(2*j);
        }
        L.A.push_back({0,0,F,0,(mask)((v&1)*57+(v&6))});
    }
    options.push_back(L);
 }
 string s;int found=0;
 while(cin>>s){
    for(int i=0;i<n;i++){
        if(i)cin>>s;
        for(int j=0;j<K;j++){ord[i][j]=s[j]-'0';ci[ord[i][j]*4+i]=j;}
    }
    for(int j=0;j<4096;j++){
        for(int i=0;i<n;i++)modes[i]=(j>>(3*i))&7;
        if(test()&&++found>=atoi(argv[2]))return 0;
    }
    cerr<<evals<<" "<<pass<<" "<<found<<endl;
 }
 printf("tested %d pass %d found %d\n",evals,pass,success);
}
