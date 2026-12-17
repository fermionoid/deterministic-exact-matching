#define main unused_main
#include "ultra_check_142_lp.cpp"
#undef main
#include <random>
#include <cstdlib>
using namespace std;
int place[64],other[64],ix[10][10],occ[64];
mask O[64],both[64];
void gen(mask U,mask T){
    if(!U){R.push_back(T);return;}
    int x=-1,best=5;
    for(mask s=U;s;s&=s-1){
        int v=__builtin_ctzll(s),k=__builtin_popcountll(U&O[v]);
        if(!k)return;
        if(k<best){best=k;x=v;if(k==1)break;}
    }
    for(mask s=U&O[x];s;s&=s-1){
        int y=__builtin_ctzll(s),a=min(x,y),b=max(x,y);
        mask t=b>=n*l&&a<n*l?(1ull<<occ[a]):(a==n*l-2&&b==n*l-1);
        gen(U^(1ull<<x)^(1ull<<y),T|t);
    }
}
int main(int argc,char**argv){
    if(argc<5)return 2;
    n=atoi(argv[1]);int trials=atoi(argv[2]),mode=atoi(argv[3]);
    mt19937 rng(atoi(argv[4]));limit=1500;
    l=2*(n-1);d=n*l+1;
    if(n>5)return 2;
    int vertices=n*l;
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
        ix[i][j]=vertices;ix[j][i]=vertices+1;vertices+=2;
    }
    int tried=0,found=0;
    for(int trial=0;trial<trials;trial++){
        fill(O,O+64,0ull);
        auto conn=[](int a,int b){O[a]|=1ull<<b;O[b]|=1ull<<a;};
        for(int i=0;i<n*l;i++)conn(i,(i+1)%(n*l));
        for(int i=n*l;i<vertices;i+=2)conn(i,i+1);
        vector<int> perm,rev;
        int sig=0;
        for(int i=0;i<n;i++){
            if(!i||!(mode&1)){
                perm.clear();rev.clear();
                for(int a=n-1;a>0;a--)perm.push_back(a);
                for(int a=1;a<n-1;a++)rev.push_back(a);
                if(!(mode&2))shuffle(perm.begin(),perm.end(),rng);
                shuffle(rev.begin(),rev.end(),rng);sig=rng()>>(32-(n-2));
            }
            place[i*l]=i*l;place[i*l+l-1]=i*l+l-1;
            for(int h=0;h<n-2;h++){
                int x=i*l+2*rev[h];
                place[i*l+1+2*h]=x-1+((sig>>h)&1);
                place[i*l+2+2*h]=x-((sig>>h)&1);
            }
            for(int h=0;h<n-1;h++){
                int a=i*l+2*h,b=ix[i][(perm[h]+i)%n];
                if((mode&4)&&rng()%2)b^=1;
                other[a]=b;other[a+1]=b^1;
                for(int u:{a,a+1}){conn(place[u],other[u]);occ[place[u]]=1+u;}
            }
        }
        R.clear();gen((1ull<<vertices)-1,0);
        sort(R.begin(),R.end());R.erase(unique(R.begin(),R.end()),R.end());
        N=R.size();Q.clear();
        Basis B;bool ok=true;
        for(int i=0;i<n;i++){
            mask v=(((1ull<<l)-1)<<(1+i*l))+(i<n-1);
            Q.push_back(v);ok&=B.add(v);
        }
        for(mask a:Q)for(mask b:Q)if(a<b)for(mask v:R)
            if(!(v&~(a|b))&&(!((a&b)&1)||(v&1))&&binary_search(R.begin(),R.end(),a+b-v))ok&=B.add(v);
        if(!ok)continue;
        ++tried;nodes=0;
        if(solve(B)){
            printf("graph %d %d %d %lld\n",n,trial,N,nodes);
            for(int i=0;i<n*l;i++)printf("(%d,%d),",place[i],other[i]);puts("");
            fflush(stdout);
            if(++found>=3)break;
        }
    }
    printf("attempts %d found %d\n",tried,found);
}
