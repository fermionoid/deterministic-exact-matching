// Independent enumeration: paths numbered by their vertex positions, not a graph library.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <random>
using namespace std;
using mask=uint64_t;
int n, mate[124], site[124], entry[62];
mask basis_rows[62], meet[62], all, cycles[50000];
long long visited, tested, pairwise, rankok, cover, countcut, separable;
bool crosscheck;
int low, start, nc;
const mask RHS=mask(1)<<63;
inline mask bit(int i){return mask(1)<<i;}
inline bool add(mask x){
    if(__builtin_popcountll(x)<3) return false;
    for(int i=0;i<nc;i++)if(!(cycles[i]&x)) return false;
    if(nc>=49999){++countcut;return false;}
    cycles[nc++]=x;
    for(mask q=all^x;q;q&=q-1)meet[__builtin_ctzll(q)]&=x;
    return true;
}
inline bool dfs(int end,mask x){
    for(int a=end-1;a<=end+1;a+=2){
        if(a<0||a>=2*n)continue;
        if(a==start){if(!add(x))return false;continue;}
        int j=site[a];
        if(j<=low||x&bit(j))continue;
        if(!dfs(mate[a],x|bit(j)))return false;
    }
    return true;
}
bool test(){
    ++tested;
    nc=0;
    for(int i=0;i<n;i++)meet[i]=all;
    for(low=0;low<n;low++){
        start=entry[low];
        if(!dfs(mate[start],bit(low)))return false;
    }
    ++pairwise;
    bool need3=true;
    for(int i=0;i<n;i++)if(meet[i]!=0)need3=false;
    if(need3)++cover;
    if(!need3&&!crosscheck)return false;
    fill(basis_rows,basis_rows+n,0);
    for(int i=0;i<nc;i++){
        mask x=cycles[i]|RHS;
        while(x&all){
            int k=__builtin_ctzll(x);
            if(!basis_rows[k]){basis_rows[k]=x;break;}
            x^=basis_rows[k];
        }
        if(x==RHS)return false;
    }
    ++separable;
    if(!need3)return false;
    ++rankok;
    mask p=0;
    for(int j=n-1;j>=0;j--)if(basis_rows[j] &&
        (__builtin_parityll(basis_rows[j]&p)^bool(basis_rows[j]&RHS)))p|=bit(j);
    printf("FOUND n=%d labels=%llu nc=%d\n",n,(unsigned long long)p,nc);
    for(int i=0;i<n;i++)printf("(%d,%d,%d),",entry[i],mate[entry[i]],int((p>>i)&1));
    printf("\n");
    for(int i=0;i<nc;i++)printf("%llu ",(unsigned long long)cycles[i]);
    printf("\n");fflush(stdout);
    return true;
}
inline bool bad(int a,int b){
    if(abs(a-b)==1)return true;
    for(int x=a-1;x<=a+1;x+=2){
        if(x<0||x>=2*n)continue;
        if(mate[x]>=0&&abs(mate[x]-b)==1)return true;
    }
    return false;
}
bool enumerate(int k,int i){
    if(k==n) return test();
    ++visited;
    while(mate[i]!=-1)++i;
    for(int j=i+2;j<2*n;j++)if(mate[j]<0&&!bad(i,j)){
        mate[i]=j;mate[j]=i;site[i]=site[j]=k;entry[k]=i;
        if(enumerate(k+1,i+1))return true;
        mate[i]=mate[j]=-1;
    }
    return false;
}
void report(){
    printf("n=%d visits=%lld tested=%lld intersect=%lld tau>=3=%lld good=%lld cap=%lld\n",n,visited,tested,pairwise,cover,rankok,countcut);
    if(crosscheck)printf("separable=%lld\n",separable);
    fflush(stdout);
}
int main(int argc,char**argv){
    int first=argc>1?atoi(argv[1]):3,last=argc>2?atoi(argv[2]):9;
    long long reps=argc>3?atoll(argv[3]):0;
    crosscheck=argc>4&&atoi(argv[4])!=0;
    mt19937_64 rng(18216572);
    for(n=first;n<=last;n++){
        if(n<1||n>60)return 1;
        all=bit(n)-1;
        visited=tested=pairwise=rankok=cover=countcut=0;
        separable=0;
        fill(mate,mate+2*n,-1);
        if(!reps){
            if(enumerate(0,0))return 0;
        }else{
            int perm[124];iota(perm,perm+2*n,0);
            for(long long trial=0;trial<reps;trial++){
                visited++;
                shuffle(perm,perm+2*n,rng);
                fill(mate,mate+2*n,-1);
                int k=0;
                for(;k<n;k++){
                    int i=perm[2*k],j=perm[2*k+1];
                    if(bad(i,j))break;
                    mate[i]=j;mate[j]=i;site[i]=site[j]=k;entry[k]=i;
                }
                if(k==n&&test())return 0;
            }
        }
        report();
    }
    return 0;
}
