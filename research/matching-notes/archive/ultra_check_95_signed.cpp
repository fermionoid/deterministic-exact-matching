// Search cyclic orders and signs in signed contact graphs with n^2 <= 64.
// Input m [max column orders per split], e.g. ./ultra_check_95_signed 6
#include <cstdio>
#include <cstdlib>
#include <algorithm>
#include <array>
#include <numeric>
#include <cassert>
using namespace std;
using bits=__uint128_t;
using U=unsigned long long;
using Word=array<int,8>;
constexpr bits lo=(bits(0x5555555555555555ULL)<<64)|0x5555555555555555ULL;
bits bit(int k){return bits(1)<<k;}
int low(bits z){return U(z)?__builtin_ctzll(U(z)):64+__builtin_ctzll(U(z>>64));}
bits swapF(bits mask){return ((mask&lo)<<1)|((mask>>1)&lo);}
struct Graph {
    bits adj[128]{};
    void edge(int a,int b){
        adj[a]|=bit(b);
        adj[b]|=bit(a);
    }
    // F is implicit. If no vertex has its F-mate deleted, use F. Otherwise
    // branch on a vertex needing an external edge. This exhausts all PMs.
    bool pm(bits gone) const{
        bits req=swapF(gone)&~gone;
        if(!req) return true;
        int u=low(req);
        bits candidates=adj[u]&~gone;
        while(candidates && (candidates&(candidates-1)) && (req&=req-1)){
            int v=low(req);
            bits alt=adj[v]&~gone;
            if(!(alt&(alt-1))) {u=v;candidates=alt;}
        }
        for(gone|=bit(u);candidates;candidates&=candidates-1)
            if(pm(gone|(candidates&-candidates))) return true;
        return false;
    }
};
void printorder(const Word& z,int n){
    for(int k=0;k<n;k++) printf("%d",z[k]);
}
int main(int argc,char**argv){
    int n=argc>1?atoi(argv[1]):6;
    assert(n>=3&&n<=8);
    int limit=argc>2?atoi(argv[2]):0;
    int signs=1<<(n-1); // modulo reversal of all Q paths
    long long tries=0;
    Word w{},z{}; iota(w.begin(),w.begin()+n,0);
    for(int t=n/2;t>=1;t--){
        int cols=0;
        do {
            // normalize columns by subtracting each row's own index, then
            // translate and dilate all offsets by a unit modulo n.
            bool bad=false;
            for(int a=2;a<n;a++) if(gcd(a,n)==1 && a*w[1]%n<w[1]) bad=true;
            if (bad) continue;
            Graph h;
            for(int i=0;i<n;i++){
                int v=-1;
                for(int k=0;k<n;k++){
                    int u=2*(i*n+(i+w[k])%n);
                    if(k && k!=t) h.edge(v^1,u);
                    v=u;
                }
            }
            bits row=bit(2*w[0])|bit(2*w[t-1]+1)|bit(2*w[t])|bit(2*w[n-1]+1);
            iota(z.begin(),z.begin()+n,0);
            do {
                int pos[8][8];
                for(int j=0;j<n;j++) for(int k=0;k<n;k++)
                    pos[j][k]=2*(((n+j-z[k])%n)*n+j);
                ++cols;
                for(int s=0;s<signs;s++){
                    ++tries;
                    Graph g=h;
                    for(int j=0;j<n;j++){
                        for(int k=1;k<n;k++)
                            g.edge(pos[j][k-1]^1^((s>>(k-1))&1),pos[j][k]^((s>>k)&1));
                    }
                    bool fails=true;
                    for(int k=1;k<=n&&fails;k++){
                        int j=z[k%n];
                        bits pair=bit(pos[j][0]^(s&1))|bit(pos[j][n-1]^1);
                        if(!(pair&row) && g.pm(pair|row)) fails=false;
                    }
                    if(fails){
                        printf("n=%d t=%d w=",n,t);printorder(w,n);
                        printf(" z=");printorder(z,n);printf(" signs=");
                        for(int k=0;k<n;k++)printf("%c",((s>>k)&1)?'-':'+');
                        printf(" tries=%lld\n",tries);return 0;
                    }
                }
                if(limit&&cols>=limit) break;
            }while(next_permutation(z.begin(),z.begin()+n));
            if(limit&&cols>=limit)break;
        }while(next_permutation(w.begin()+1,w.begin()+n));
        printf("n=%d t=%d cumulative tries=%lld\n",n,t,tries);fflush(stdout);
        iota(w.begin(),w.begin()+n,0);
    }
}
