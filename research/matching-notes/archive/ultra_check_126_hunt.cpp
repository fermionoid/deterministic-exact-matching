#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
#include <unordered_map>
#include <cassert>
#include <cstdlib>
using namespace std;
using U=unsigned;
using W=uint64_t;
int n,d;
using P=vector<int>;
struct Side { U ext,drop; };
struct Ridge {
    U R;
    int key;
    int len=0;
    int nxt[128];
};
struct Layer {
    vector<U> ridges;
    vector<Side> info;
    vector<int> id;
    vector<Ridge> G;
    int k;
    int cnt=0,yes=0,dup=0,traps=0;
    bool dense;
    unordered_map<U,Side> sparse;
    unordered_map<U,int> num;
    void consider(U R) {
        U vm=(1u<<n)-1;
        U L=vm^R;U pair=0,drop=0;
        for(U m=L;m;m&=m-1){
            int i=__builtin_ctz(m),j=(i+1)%n,t=1;
            U h=0;
            for(;R>>j&1;j=(j+1)%n,++t)if(t%2)h|=1u<<j;
            if(t%2==0){
                if(pair){pair=0;break;}
                pair=(1u<<i)|(1u<<j);drop=h;
            }
        }
        if(pair){
            if(dense){ridges.push_back(R);info[R]={pair,drop};}
            else if(sparse.emplace(R,Side{pair,drop}).second)ridges.push_back(R);
        }
    }
    void enumerate(int i,int r,U mask){
        if(!r){consider(mask);return;}
        for(;i<=n-r;++i)enumerate(i+1,r-1,mask|(1u<<i));
    }
    Layer(int d0):k(d0),dense(n<=23){
        if(dense){info.resize(1<<n);id.resize(1<<n,-1);}
        enumerate(0,2*k-1,0);
        G.resize(min(100000,ridgeCount()));
    }
    int ridgeCount(){return (int)ridges.size();}
    Side getinfo(U mask){
        if(dense)return info[mask];
        auto x=sparse.find(mask);return x==sparse.end()?Side{0,0}:x->second;
    }
    bool test(const P&B, bool silent=false){
        ++cnt;
        int off=n/2;
        U lo[65536],hi[65536];lo[0]=hi[0]=0;
        for(int i=0;i<n;++i){
            int t=i<off?i:i-off;
            auto a=i<off?lo:hi;
            for(int j=0;j<(1<<t);++j)a[(1<<t)+j]=a[j]|(1u<<B[i]);
        }
        auto move=[&](U m){return lo[m&((1u<<off)-1)]|hi[m>>off];};
        vector<Side> bis;
        vector<int> succ,keys;
        vector<int> live;
        unordered_map<W,int> table;
        int z=0;
        for(U I:ridges){
            U R=move(I);
            if(!getinfo(R).ext)continue;
            U a=getinfo(R).ext,b=move(getinfo(I).ext);
            int key=table.try_emplace((W(a)<<n)|b,table.size()).first->second;
            if(key==(int)keys.size())keys.push_back(0);
            if(z>=G.size())G.resize(z*2); if(dense)id[R]=z;else num[R]=z;G[z].R=R;G[z].key=key;G[z].len=0;
            bis.push_back({b,move(getinfo(I).drop)});
            succ.push_back(a&b);
            if(!(a&b)){keys[key]++;live.push_back(z);}
            ++z;
        }
        if(z==(int)live.size())return false;
        ++yes;
        if(z==(int)keys.size())return false;
        ++dup;
        for(auto i:live){
            Ridge &r=G[i];Side a=getinfo(r.R),b=bis[i];
            for(int j=0;j<2;++j){
                for(U x=a.ext;x;x&=x-1)for(U y=b.drop;y;y&=y-1){
                    U rr=r.R^(x&-x)^(y&-y);
                    int t=dense?id[rr]:num.at(rr);assert(t>=0&&G[t].R==rr&&r.len<128);
                    r.nxt[r.len++]=t;
                }
                swap(a,b);
            }
        }
        int h=-1;
        while(h!=(int)live.size()){
            h=live.size();int m=0;
            for(int i:live){
                Ridge &r=G[i];bool good=true;
                for(int j=0;j<r.len;++j)if(!keys[G[r.nxt[j]].key]){good=false;break;}
                if(good)live[m++]=i;else --keys[r.key];
            }
            live.resize(m);
        }
        if(live.empty())return false;
        ++traps;
        auto log=[&](){cout<<"n "<<n<<" d "<<k<<" B";for(int v:B)cout<<" "<<v;
            cout<<" V "<<z<<" success "<<count_if(succ.begin(),succ.end(),[](int x){return x!=0;})<<" keys "<<keys.size()<<" live "<<live.size();};
        for(int i:live)if(n<=23||G[i].R&1)for(int mode=0;mode<8;++mode){
            vector<int> q={i},seen(keys.size());seen[G[i].key]=1;bool ok=false;
            for(int at=0;at<(int)q.size()&&!ok;++at){
                Ridge &r=G[q[at]];
                int a[128];copy(r.nxt,r.nxt+r.len,a);
                if(mode==1||mode==2)sort(a,a+r.len,[&](int x,int y){return G[x].R<G[y].R;});
                if(mode==4||mode==5)sort(a,a+r.len,[&](int x,int y){return G[x].key<G[y].key;});
                if(mode==6||mode==7)sort(a,a+r.len,[&](int x,int y){return G[x].len<G[y].len;});
                if(mode==2||mode==3||mode==5||mode==7)reverse(a,a+r.len);
                for(int j=0;j<r.len;++j){
                    int v=a[j];
                    if(succ[v]){ok=true;break;}
                    if(!seen[G[v].key]){seen[G[v].key]=1;q.push_back(v);}
                }
            }
            if(!ok){
                log();cout<<" FAIL start "<<G[i].R<<" mode "<<mode<<" visited "<<q.size()<<endl;
                return true;
            }
        }
        // Layer-by-layer search. Within one layer favor a parent which
        // will not discover an unsafe representative under any new key.
        vector<int> safe(z,0);for(int i:live)safe[i]=1;
        vector<vector<int>> risk(z);
        for(int i:live)for(int j=0;j<G[i].len;++j)if(!safe[G[i].nxt[j]])risk[i].push_back(G[G[i].nxt[j]].key);
        for(int s:live)if((G[s].R&1)&&risk[s].empty())for(int mode=0;mode<2;++mode){
            vector<int> active={s},seen(keys.size());seen[G[s].key]=1;
            int count0=1;
            bool over=false;
            while(!active.empty()&&!over){
                vector<int> next0;
                while(!active.empty()){
                    int r=-1;
                    for(int j=0;j<(int)active.size();++j){
                        bool ok=true;
                        for(int h:risk[active[j]])if(!seen[h]){ok=false;break;}
                        if(ok){r=j;break;}
                    }
                    if(r<0){over=true;break;}
                    int x=active[r];active.erase(active.begin()+r);
                    for(int j=0;j<G[x].len;++j){
                        int y=G[x].nxt[j];
                        if(!seen[G[y].key]){
                            seen[G[y].key]=1;next0.push_back(y);++count0;
                        }
                    }
                }
                if(mode)reverse(next0.begin(),next0.end());
                active.swap(next0);
            }
            if(!over){log();cout<<" LAYER_FAIL "<<G[s].R<<" mode "<<mode<<" count "<<count0<<endl;return true;}
        }
        if(!silent&&traps<=3){log();cout<<" kernel only"<<endl;}
        return false;
    }
};
int main(int argc,char**argv){
    if(argc<3){cerr<<"usage: hunt odd_n mode [first_d last_d]\n";return 2;}
    n=atoi(argv[1]);int rounds=atoi(argv[2]);
    if(n<7||n>31||n%2==0)return 2;
    int start=argc>3?atoi(argv[3]):2,end=argc>4?atoi(argv[4]):(n-3)/2;
    if(start<2||start>end||end>(n-3)/2)return 2;
    vector<Layer>L;for(int i=start;i<=end;++i)L.emplace_back(i);
    mt19937 rng(126+n);
    P B(n);iota(B.begin(),B.end(),0);
    if(rounds==-2){
        for(int t=2;t<=n/2;++t)if(gcd(t,n)==1){
           int r=1;while(t*r%n!=1)++r;
           if(min(r,n-r)<t)continue;
           for(int i=0;i<n;++i)B[i]=i*t%n;
           for(auto&l:L)if(l.test(B))return 0;
        }
    }else if(rounds<0){
        auto attempt=[&](){
            for(auto&l:L)if(l.test(B,true))exit(0);
        };
        for(int w=2;w<=n/2;++w)if(gcd(w,n)==1){
            for(int i=0;i<n;++i)B[i]=i*w%n;
            attempt();
            for(int j=1;j<n;++j){
                swap(B[0],B[j]);attempt();
                for(int h=0;h<n;++h)for(int t=h+1;t<n;++t){
                    swap(B[h],B[t]);attempt();swap(B[h],B[t]);
                }
                swap(B[0],B[j]);
                reverse(B.begin(),B.begin()+j);attempt();
                for(int h=0;h<n;++h)for(int t=h+1;t<n;++t){
                    reverse(B.begin()+h,B.begin()+t+1);attempt();reverse(B.begin()+h,B.begin()+t+1);
                }
                reverse(B.begin(),B.begin()+j);
            }
        }
    }else if(!rounds){
        do{
            if(B[1]>B[n-1])continue;
            // rotate shortest arc to start, reflect labels to increase.
            int s=B[1];
            bool bad=false;
            for(int i=0;i<n;++i){
                int t=abs(B[i]-B[(i+1)%n]);
                if(s>min(t,n-t)){bad=true;break;}
            }
            if(!bad)for(auto& l:L)if(l.test(B))return 0;
        }while(next_permutation(B.begin()+1,B.end()));
    }else for(int it=0;it<rounds;++it){
        shuffle(B.begin(),B.end(),rng);
        if(it%4!=0){
            int t=2+rng()%(n/2-1);
            while(gcd(t,n)!=1)t++;
            for(int i=0;i<n;++i)B[i]=t*i%n;
            for(int j=0;j<it%5;++j)swap(B[rng()%n],B[rng()%n]);
        }
        for(auto&l:L)if(l.test(B))return 0;
    }
    for(auto&l:L)cout<<n<<" "<<l.k<<" checked "<<l.cnt<<" yes "<<l.yes<<" dup "<<l.dup<<" traps "<<l.traps<<endl;
}

