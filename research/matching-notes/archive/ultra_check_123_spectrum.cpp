// Standalone finite-field nonvanishing checks for crossed odd cycles.
// All positive conclusions are exact nonzero coefficient certificates.
// A zero is only a flag. Compare with exact enumeration on small instances.
#define main scorer_main
#include "ultra_check_123_search.cpp"
#undef main
#include <cassert>
#include <set>
using namespace std;
const int M=1000003,L=257;
int H[L][L],P0[L][L],C[L][L];
using Vec=vector<int>;
int mul(int a,int b){return (int64_t)a*b%M;}
int add(int a,int b){int t=a+b;return t>=M?t-M:t;}
int sub(int a,int b){int t=a-b;return t<0?t+M:t;}
int inv(int a){
    assert(a);
    int s=1;
    for(int j=M-2;j;j>>=1,a=mul(a,a))if(j&1)s=mul(s,a);
    return s;
}
Vec trial(const Vec& B,mt19937_64& seed){
    int N=B.size();
    assert(N<L && N%2==1);
    for(int i=0;i<N;++i)fill(C[i],C[i]+N,0);
    Vec u(N);
    for(int i=0;i<N;++i){
        u[i]=1+seed()%(M-1);
        int a=B[i],b=B[(i+1)%N];
        C[a][b]=1+seed()%(M-1);C[b][a]=M-C[a][b];
    }
    // H=-AC, where A_i,i+1=u[i] around the natural cycle.
    for(int i=0;i<N;++i){
        int l=(i+N-1)%N,r=(i+1)%N;
        for(int j=0;j<N;++j)H[i][j]=sub(mul(u[l],C[l][j]),mul(u[i],C[r][j]));
    }
    for(int s=1;s<N;++s){
        int r=s;
        while(r<N&&!H[r][s-1])++r;
        if(r==N)continue;
        if(s!=r){
            for(int j=0;j<N;++j)swap(H[r][j],H[s][j]);
            for(int i=0;i<N;++i)swap(H[i][r],H[i][s]);
        }
        int v=inv(H[s][s-1]);
        for(int i=s+1;i<N;++i)if(H[i][s-1]){
            int a=mul(v,H[i][s-1]);
            for(int j=s-1;j<N;++j)H[i][j]=sub(H[i][j],mul(a,H[s][j]));
            for(int j=0;j<N;++j)H[j][s]=add(H[j][s],mul(a,H[j][i]));
        }
    }
    P0[0][0]=1;
    for(int r=0;r<N;++r){
        int *cur=P0[r+1];
        cur[0]=0;copy(P0[r],P0[r]+r+1,cur+1);
        int m=1;
        for(int j=r;j>=0;--j){
            if(j<r)m=mul(m,H[j+1][j]);
            int a=mul(m,H[j][r]);
            if(a)for(int t=0;t<=j;++t)cur[t]=sub(cur[t],mul(a,P0[j][t]));
        }
    }
    Vec R(N/2+1);R[0]=1;
    for(int i=1;i<=N/2;++i){
        int a=P0[N][N-i];
        for(int j=1;j<i;++j)a=sub(a,mul(R[j],R[i-j]));
        R[i]=mul(a,(M+1)/2);
    }
    Vec test(N+1);
    for(int i=0;i<=N/2;++i)for(int j=0;j<=N/2;++j)
        test[N-i-j]=add(test[N-i-j],mul(R[i],R[j]));
    assert(equal(test.begin(),test.end(),P0[N]));
    return R;
}
long long orders,targets,flags,reruns;
void run(const Vec& b,mt19937_64& rng,bool small=false,bool step=false){
    int N=b.size();
    Vec w=b;sort(w.begin(),w.end());
    for(int i=0;i<N;++i)assert(w[i]==i);
    ++orders;
    Vec v=trial(b,rng);
    bool rerun=false;
    for(int j=0;j<=N/2;++j)if(!v[j]&&(small||N>=3*(N-2*j)-2))rerun=true;
    if(rerun){
        ++reruns;
        Vec w2=trial(b,rng);
        for(int j=0;j<=N/2;++j)v[j]|=w2[j];
    }
    if(small){
        P x={};copy(b.begin(),b.end(),x.begin());
        for(int j=0;j<=N/2;++j){
            init(N,N-2*j);
            assert((score(x)>0)==(v[j]>0));
        }
    }
    for(int j=0;j<=N/2;++j){
        int K=N-2*j;
        if(step && (b[1]==2 || b[1]==N/2)){
            bool possible=(!(j%2)||j>=K);
            assert(!v[j]||possible);
        }
        if(K<3 || N<3*K-2)continue;
        ++targets;
        if(!v[j]){
            ++flags;
            cout<<"FLAG "<<N<<" "<<K;
            for(int t:b)cout<<" "<<t;
            cout<<endl;
        }
    }
}
void stats(const char* title){
    cout<<title<<" orders "<<orders<<" triples "<<targets<<" flags "<<flags<<" reruns "<<reruns<<endl;
    orders=targets=flags=reruns=0;
}
int main(int argc,char**argv){
    mt19937_64 rng(12300007);
    int maxN=(argc>1?atoi(argv[1]):161),reps=(argc>2?atoi(argv[2]):150);
    for(int N=5;N<=15;N+=2){
        Vec b(N);iota(b.begin(),b.end(),0);
        for(int i=0;i<300;++i){
            shuffle(b.begin(),b.end(),rng);
            run(b,rng,true);
        }
    }
    stats("enumeration cross-check");
    for(int N=7;N<=maxN;N+=2){
        for(int a=1;2*a<N;++a)if(gcd(a,N)==1){
            Vec b(N);
            for(int i=0;i<N;++i)b[i]=i*a%N;
            run(b,rng,false,true);
        }
    }
    stats("multipliers");
    for(int N=13;N<=93;N+=2){
        auto unit=[&](){int a; do{a=1+rng()%(N-1);}while(gcd(a,N)>1);return a;};
        for(int mode=0;mode<8;++mode)for(int i=0;i<reps;++i){
            int L=2+rng()%min(16,N-1);
            Vec b(N),pat(L);iota(b.begin(),b.end(),0);iota(pat.begin(),pat.end(),0);
            shuffle(pat.begin(),pat.end(),rng);
            int a=1,t=2;
            if(mode==0){ // repeated local blocks, in the step-2 slots
                for(int j=0;j+L<=N;j+=L)
                    for(int h=0;h<L;++h)b[j+h]=j+pat[h];
            }else if(mode==1){ // independent parity-preserving permutations
                for(int j=2;j<N;++j)swap(b[j],b[j%2+2*(rng()%(j/2+1))]);
            }else if(mode==2){ // separated defects
                int changes=1+rng()%5;
                while(changes--)swap(b[rng()%N],b[rng()%N]);
            }else if(mode==3){ // arbitrary one-step block permutation
                vector<Vec> blocks;
                for(int j=0;j<N;j+=L){
                    blocks.emplace_back(b.begin()+j,b.begin()+min(N,j+L));
                    if(rng()&1)reverse(blocks.back().begin(),blocks.back().end());
                }
                shuffle(blocks.begin(),blocks.end(),rng);
                b.clear();for(auto &h:blocks)b.insert(b.end(),h.begin(),h.end());
            }else if(mode==4){ // left and right unit multipliers, repeated braid
                for(int j=0;j+L<=N;j+=L)
                    for(int h=0;h<L;++h)b[j+h]=j+pat[h];
                a=unit();t=unit();
            }else if(mode==5){ // order in a transposed matrix with a short last row
                int r=0;
                for(int j:pat)for(int h=j;h<N;h+=L)b[r++]=h;
                a=unit();t=unit();
            }else if(mode==6){ // affine scrambling of two monotone strands
                for(int j=0;j+L<=N;j+=L)if(rng()&1)reverse(b.begin()+j,b.begin()+j+L);
                a=unit();t=unit();
            }else{ // base permutation replicated with an independent final piece
                for(int j=0;j+L<=N;j+=L){
                    int s=rng()%L;
                    for(int h=0;h<L;++h)b[j+h]=j+pat[(h+s)%L];
                }
                t=1;
            }
            Vec v(N);
            for(int j=0;j<N;++j)v[j]=(b[j*t%N]*a)%N;
            run(v,rng);
        }
    }
    stats("eight structured families");
}

