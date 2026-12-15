// Round 207. Search P1F, count exact three-circle witnesses or stop at first.
#include <iostream>
#include <vector>
#include <algorithm>
#include <numeric>
#include <cstdint>
#include <array>
#include <random>
using namespace std;
using mask = uint64_t;
int n, p[32], trace, min_k;
mask more[64], paired[32];
uint64_t raw, tested,fail,mincount[32], maxchecked[32],checked,hist[32];
int savep[32][32];

bool tour(int d) {
    int x=0,t=0;
    do{x=(p[x]+d)%n; t++;}while(x);
    return t==n;
}
bool canonical(){
    // quotient by rotations through 2 and reflections j -> 2a+1-j
    int inv[32];for(int j=0;j<n;j++)inv[p[j]]=j;
    for(int a=0;a<n;a++)for(int b=0;b<2;b++) {
        for(int i=0;i<n;i++){
            int v=b?(a-inv[(a-i+n)%n]+n)%n:(p[(i+a)%n]-a+n)%n;
            if(v<p[i])return false;
            if(v>p[i])break;
        }
    }
    return true;
}
inline int count_cycles(mask s) {
    int c=0;
    mask t=s;
    do {
        int i=__builtin_ctzll(t), j=i, delta=0;
        do {
            t ^= mask(1)<<j;
            delta+=1-2*(j%2);
            mask a=more[j]&s;
            j=__builtin_ctzll(a?a:s);
        } while(j!=i);
        if(!delta)return 0;
        c++;
    }while(t);
    return c;
}
bool subs(int d, int a, mask s) {
    if(!d) {
        int c=count_cycles(s);
        ++hist[c];
        checked++;
        return !trace && c==3;
    }
    for(int i=a;i<=n-d;++i)if(subs(d-1,i+1,s|paired[i]))return true;
    return false;
}
void printp(const int*v) {for(int i=0;i<n;i++)cout<<v[i]<<' ';}
void init(int m){
    n=m;
    raw=tested=fail=0;
    fill_n(mincount,32,~uint64_t(0));
    fill_n(maxchecked,32,0);
}
void test(){
    bool diam=true;
    for(int i=0;i<n;i++) {
        int x=2*i,y=2*p[i]+1;
        if(abs(x-y)!=n)diam=false;
        paired[i]=(mask(1)<<x) | (mask(1)<<y);
        more[x]=~mask(0)<<(y+1);more[y]=~mask(0)<<(x+1);
    }
    if(diam)return;
    tested++;
    for(int k=min_k;k<=n-3;k+=2) {
        checked=0;
        fill_n(hist,32,0);
        subs(k,0,0);
        if(!hist[3]) {
            ++fail;
            cout<<"FAIL "<<n<<" k="<<k<<" p=";printp(p);
            for(int i=0;i<=k+1;i++)if(hist[i])cout<<" n"<<i<<"="<<hist[i];
            cout<<endl;
        }
        if((trace && hist[3]<mincount[k]) || (!trace && checked>maxchecked[k])) {
            copy_n(p,n,savep[k]);
            mincount[k]=hist[3];
            maxchecked[k]=checked;
        }
    }
}
void rec(int i,mask allowed){
    if(i==n){
        ++raw;
        if(canonical())test();
        return;
    }
    mask left=allowed;
    while(left) {
        int j=__builtin_ctzll(left);
        left&=left-1;
        p[i]=j;
        bool pass=true;
        if (i<n-1)for(int inc=0;inc<=1;inc++) {
            int a=(j+inc)%n;
            while(a<i)a=(p[a]+inc)%n;
            if(a==i){pass=false;break;}
        }
        if(pass)rec(i+1,allowed^(mask(1)<<j));
    }
}
void report(){
    cout<<"m="<<n<<" P1F="<<raw<<" tested="<<tested<<" fail="<<fail<<(trace?" min count ":" max tries ");
    for(int k=min_k;k<=n-3;k+=2)cout<<k<<"->"<<(trace?mincount[k]:maxchecked[k])<<" ";
    cout<<endl;
    if(trace)for(int k=min_k;k<=n-3;k+=2) {
        cout<<"min k="<<k<<" ";printp(savep[k]);cout<<endl;
    }
}
int main(int argc,char**argv) {
    if(argc<2)return 1;
    init(atoi(argv[1]));
    if(n<5 || n>31 || !(n&1))return 1;
    trace=argc>=3?atoi(argv[2]):0;
    min_k=argc>=4?atoi(argv[3]):2;
    rec(0,(1ull<<n)-1);
    report();
    return 0;

}
