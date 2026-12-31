#define main unused_main
#include "ultra_check_142_lp.cpp"
#undef main
#include <random>
#include <cstdlib>
using namespace std;
int IX[12][12],a[12],cnt,okcnt;
vector<vector<int>> ord;
int steps[12];
void gen(int i,mask T,int first,int prev){
    if(i==n){if(first==prev)R.push_back(T|first);return;}
    auto emit=[&](int b,int start,int end){
        if(i&&prev!=start)return;
        gen(i+1,T|((mask)b<<steps[i]),!i?start:first,end);
    };
    int h=ord[i].size();
    for(int b=0;b<(1<<(h+1));b++){
        bool yes=true;
        for(int j=0;j<h;j++)if(ord[i][j]<i){
            int k=IX[ord[i][j]][i];
            int x=(T>>k&1)-(T>>(k+1)&1);
            if((b>>j&1)-(b>>(j+1)&1)!=x||((b>>j&1)+(T>>(k+1)&1)>1)){yes=false;break;}
        }
        if(yes){emit(b,b&1,b>>h);if(!b)emit(0,1,1);}
    }

}
bool test(){
    d=1;
    for(int i=0;i<n;i++){
        steps[i]=d;
        for(int j:ord[i])IX[i][j]=d++;
        d++;
    }
    R.clear();gen(0,0,0,0);
    sort(R.begin(),R.end());R.erase(unique(R.begin(),R.end()),R.end());
    N=R.size();Q.clear();
    Basis B;bool ok=true;
    for(int i=0;i<n;i++){
        mask v=(((1ull<<(ord[i].size()+1))-1)<<steps[i])|1;
        if(!binary_search(R.begin(),R.end(),v))abort();
        Q.push_back(v);ok&=B.add(v);
    }
    for(mask a:Q)for(mask b:Q)if(a<b)for(mask v:R)
        if(!(v&~(a|b))&&(v&1)&&binary_search(R.begin(),R.end(),a+b-v))ok&=B.add(v);
    if(!ok)return false;
    ++cnt;nodes=0;
    if(solve(B)){
        ++okcnt;
        printf("core %d %d %lld ",cnt,N,nodes);
        for(auto& v:ord){for(int j:v)printf("%d",j);printf(" ");}
        puts("");fflush(stdout);return true;
    }
    return false;
}
void rec(int i){
    if(i==n){test();return;}
    sort(ord[i].begin(),ord[i].end());
    do{rec(i+1);}while(next_permutation(ord[i].begin(),ord[i].end()));
}
int main(int argc,char**argv){
    n=atoi(argv[1]);limit=atoi(argv[2]);
    ord.resize(n);
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j)ord[i].push_back(j);
    if(n<=4)rec(0);else{
        mt19937 rng(152);
        for(int k=0;k<atoi(argv[3]);k++){
            for(auto& v:ord)shuffle(v.begin(),v.end(),rng);
            if(test())break;
        }
    }
    printf("core total %d pass %d\n",cnt,okcnt);
    return 0;
}
