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

void add_local(vector<int> P){
    int g=0;
    string name="";
    vector<int>T;
    for(int v:P)if(v)g++;
    int u=2*g+1;
    T.push_back(0);
    for(int v:P){
        if(!v){T.push_back(-1);name+='.';}
        else{
            T.push_back(2*abs(v)-1+(v<0));T.push_back(2*abs(v)-(v<0));
            name+=v<0?'A'+abs(v)-1:'a'+v-1;
        }
    }
    T.push_back(u);
    // P must be a single alternating circuit with the original Y side.
    int conn[32],last=0;
    vector<int> seq{0};
    for(int v:P)if(v){seq.push_back(2*abs(v)-1+(v<0));seq.push_back(2*abs(v)-(v<0));}
    seq.push_back(u);
    for(int i=0;i<=u;i+=2){conn[seq[i]]=seq[i+1];conn[seq[i+1]]=seq[i];}
    int t=0,h=0;do{t=conn[t]^1;h++;}while(t);
    if(h!=g+1)return;
    vector<pair<int,int>> edges;int nex=0;
    last=0;
    for(int v:P){
        if(v){edges.push_back({last,2*abs(v)-1+(v<0)});last=2*abs(v)-(v<0);}
        else{edges.push_back({last,2*g+2+nex++});last=2*g+2+nex++;}
    }
    edges.push_back({last,u});
    int w=edges.size();
    Local L{name,w,{},P};
    for(int a=0;a<2;a++)for(int b=0;b<2;b++){
        for(int m=0;m<(1<<w);m++){
            mask used=a+(b<<u);bool fit=true;
            for(int j=0;j<w;j++)if(m>>j&1){
                auto [p,r]=edges[j];
                mask z=(1ull<<p)|(1ull<<r);
                if(used&z){fit=false;break;}
                used|=z;
            }
            if(!fit)continue;
            int run=0;
            for(int j=0;j<=u;j++){if((used>>j)&1){if(run&1){fit=false;break;}run=0;}else run++;}
            if(!fit||run%2)continue;
            int F=int(used>>(u+1));
            L.A.push_back({a,b,F,0,(mask)m});
        }
    }
    options.push_back(L);
}
void lists(int contacts,int gmax){
    for(int g=0;g<=gmax;g++){
        vector<int> p(contacts,0);
        for(int i=1;i<=g;i++)p.push_back(i);
        do{
            if(p.front()!=0||p.back()!=0)continue;
            for(int s=0;s<(1<<g);s++){
                vector<int> z=p;for(auto& v:z)if(v&&((s>>(v-1))&1))v=-v;
                add_local(z);
            }
        }while(next_permutation(p.begin(),p.end()));
    }
}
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
int compressed;
int checks[10]={};
int passes[10]={};
bool probe(int k,int m){
    if(k==n)return false;
    bool ret=false;
    int i=k;
    for(int j=0;j<m;j++){
        modes[i]=j;
        checks[k]++;
        if(!test())continue;
        passes[k]++;
        ret=true;
        if(k+1==n)return true;
        probe(k+1,m);if(passes[3])return true;
    }
    modes[i]=compressed;return ret;
}
#ifndef ULTRA152_MULTI
int main(int argc,char**argv){
    n=4;K=n-1;limit=atoi(argv[1]);
    lists(K,atoi(argv[2]));
    mt19937 rng(512);
    if(atoi(argv[2])==2){
        auto tmp=options;options.clear();
        for(int i:{0,1,2,7,9,10,11})options.push_back(tmp[i]);
    }
    int m=options.size();
    cerr<<m<<" choices \n";
    for(int i=0;i<min(20,m);i++)cerr<<i<<"/"<<options[i].name<<" ";cerr<<"\n";
    compressed=m;
    Local ideal{"C",4,{},{}};
    ideal.A.push_back({0,0,0,0,0});
    for(int v=0;v<16;v++){
        int F=0;
        for(int j=0;j<3;j++)F|=((v>>j)&3)<<(2*j);
        ideal.A.push_back({1-(v&1),1-(v>>3),F,0,(mask)v});
    }
    options.push_back(ideal);
    string s;
    while(cin>>s){
        for(int i=0;i<n;i++){
            if(i)cin>>s;
            for(int j=0;j<K;j++){ord[i][j]=s[j]-'0';ci[ord[i][j]*4+i]=j;}
        }
        if(argc>3&&atoi(argv[3])==-1){
            for(auto&z:modes)z=compressed;
            int best=0,tot=0;
            for(int i=0;i<n;i++){
                int can=0;
                for(int j=0;j<m;j++){
                    modes[i]=j;
                    if(test())can++;
                }
                modes[i]=compressed;
                if(can==m)best++;
                tot+=!!can;
            }
            printf("partial %d %d ",best,tot);
            for(int i=0;i<n;i++){for(int j=0;j<K;j++)printf("%d",ord[i][j]);printf(" ");}
            puts("");
        }else if(argc>3&&atoi(argv[3])==-2){
            for(auto&z:modes)z=compressed;
            probe(0,m);
            if(passes[3])break;
            cout<<"tested ";for(int j=0;j<n;j++)cout<<checks[j]<<"/"<<passes[j]<<" ";cout<<endl;
        }else if(argc>3){
            for(int t=0;t<atoi(argv[3]);t++){
                for(int i=0;i<n;i++)modes[i]=(rng()%2)?rng()%m:rng()%6;
                if(test())return 0;
            }
        }else rec(0,m);
        if(success&&argc<=3)break;
    }
    printf("tested %d pass %d found %d\n",evals,pass,success);
}

#endif
