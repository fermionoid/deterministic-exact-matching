// Independent FIFO trials based on round 128 witness
// argv: 2 or Q, ordinary or enhanced, seed, spacing (0..5), optional root shift
// 29-chord graphs. Only chord incidence vectors plus 1 are needed at a fixed pair of holes.
// Matching reconstructed solely by preceding endpoint in the physical cycle.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <deque>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
constexpr int m=29,D=1656,n=2*D,r=D/2;
using U=uint32_t;
using Z=uint64_t;
int w[m]={16,13,35,17,35,16,17,17,17,13,13,13,13,13,17,16,16,16,17,17,16,13,17,17,13,16,13,16,16};
int left0[m],right0[m],chord[n],index0[n],before0[n],inside[n];
int B(int u){return u^1;}
int H(int u){return (u+(u&1?1:n-1))%n;}
int side(int u){return (u^(u/2))&1;}
struct State {int x,y;U bits;};
struct Quick {
    struct Row{U mask;int next;};
    vector<Row> rows{{0,0}};
    vector<int> heads=vector<int>(D*D);
    bool add(int id,U x){
        x|=1u<<m;
        int* a=&heads[id];
        while(*a){
            Row& e=rows[*a];
            if(__builtin_clz(e.mask)>__builtin_clz(x))break;
            x=min(x,x^e.mask);
            if(!x)return false;
            a=&e.next;
        }
        int next=*a;*a=rows.size();rows.push_back({x,next});
        return true;
    }
};
constexpr Z P=(Z(1)<<61)-1;
inline Z mul(Z a,Z b){
    __uint128_t q=(__uint128_t)a*b;
    Z t=(Z(q)&P)+Z(q>>61);
    return t>=P?t-P:t;
}
Z inv(Z a){
    if(a==1||a==P-1)return a;
    Z v=1;
    for(Z j=P-2;j;j>>=1,a=mul(a,a))if(j&1)v=mul(v,a);
    return v;
}
struct Rational {
    struct V {
        Z c[m+1]; U nz;
        bool operator==(const V& v)const{
            if(nz!=v.nz)return false;
            for(U b=nz;b;b&=b-1)if(c[__builtin_ctz(b)]!=v.c[__builtin_ctz(b)])return false;
            return true;
        }
    };
    struct Hash {
        size_t operator()(const V&v)const{
            Z h=v.nz;
            for(U b=v.nz;b;b&=b-1)h=(h*0x9e3779b97f4a7c15ULL)^(v.c[__builtin_ctz(b)]+0xf125189bd143ULL);
            return h;
        }
    };
    // Intern normalized rows. Indices are stable and pointers into the hash
    // table remain valid across rehash in C++17.
    unordered_map<V,int,Hash> types;
    vector<const V*> vec;
    struct Row {int v,next;};
    vector<Row> rows{{0,0}};
    vector<int> heads=vector<int>(D*D);
    bool add(int id,U mask){
        V x{};x.nz=mask|(1u<<m);
        for(U b=x.nz;b;b&=b-1)x.c[__builtin_ctz(b)]=1;
        int* a=&heads[id];
        while(*a){
            const V& y=*vec[rows[*a].v];
            if(__builtin_clz(y.nz)>__builtin_clz(x.nz))break;
            int k=31-__builtin_clz(y.nz);Z t=x.c[k];
            if(t){
                for(U b=y.nz;b;b&=b-1){
                    int j=__builtin_ctz(b);
                    Z z=x.c[j]+P-mul(t,y.c[j]);
                    x.c[j]=z>=P?z-P:z;
                    if(x.c[j])x.nz|=1u<<j;
                    else x.nz&=~(1u<<j);
                }
                if(!x.nz)return false;
            }
            a=&rows[*a].next;
        }
        int k=31-__builtin_clz(x.nz);
        Z z=inv(x.c[k]);
        for(U b=x.nz;b;b&=b-1){
            int j=__builtin_ctz(b);x.c[j]=mul(x.c[j],z);
        }
        assert(x.c[k]==1);
        auto [it,fresh]=types.emplace(x,int(vec.size()));
        if(fresh)vec.push_back(&it->first);
        int next=*a;*a=rows.size();rows.push_back({it->second,next});
        return true;
    }
};
#include <random>
int leftAnti=0,seed=0,spacing=0,start=0;
void init(){
    fill(chord,chord+n,-1);fill(index0,index0+n,-1);fill(inside,inside+n,-1);
    int pos=0,sum=0,extra=D-r-140;
    mt19937 rng(seed);
    if(seed>0)shuffle(w,w+m,rng);
    int gap[m]={};
    int rem=extra-m;
    for(int i=0;i<m;++i)gap[i]=1;
    if(spacing==0)for(int i=0;i<m;++i){int u=rem/(m-i);gap[i]+=u;rem-=u;}
    if(spacing==1)gap[m-1]+=rem;
    if(spacing==2||spacing==3){
        bool posi=(spacing==3);
        int count=0;
        for(int i=0;i<m;++i)if((w[i]==35||w[(i+1)%m]==35)==posi)++count;
        for(int i=0;i<m;++i)if((w[i]==35||w[(i+1)%m]==35)==posi){
            int k=rem/count;rem-=k;--count;gap[i]+=k;}
    }
    if(spacing==4||spacing==5){
        int c=spacing==4?7:3;
        for(int i=0;i<c;++i){int k=rem/(c-i);gap[rng()%m]+=k;rem-=k;}
    }
    for(int i=0;i<m;++i){
        int l=left0[i]=2*pos,h=right0[i]=l+4*w[i]-1;
        assert(h<n&&side(l)==side(h));
        chord[l]=h;chord[h]=l;index0[l]=index0[h]=i;
        for(int j=l;j<=h;++j)inside[j]=i;
        pos+=2*w[i]+gap[i];
        if(w[i]!=35)sum+=2*w[i];
        else leftAnti|=1u<<i;
    }

    assert(pos==D&&sum==r);
    for(int i=0;i<n;++i){
        if(chord[i]!=-1)assert(chord[H(i)]==-1);
        before0[i]=lower_bound(right0,right0+m,i)-right0;
    }
}
inline int mate(const State&e,int z){
    int x=e.x,y=e.y;
    if(z==x||z==y)return -1;
    if(index0[z]>=0 && (e.bits>>index0[z]&1))return chord[z];
    int t=max(x,y)-n;
    if(x<z)t=x;
    if(y<z)t=max(t,y);
    if(e.bits){
        U b=e.bits&((1u<<before0[z])-1);
        int a=inside[z];
        if(a>=0&&(e.bits>>a&1))t=max(t,left0[a]);
        else t=max(t,b?right0[31-__builtin_clz(b)]:right0[31-__builtin_clz(e.bits)]-n);
    }
    return (z+((z-t)%2?1:n-1))%n;
}
inline bool success(const State&e){
    for(int v:{H(e.x),chord[e.x]})if(v>=0&&mate(e,v)==B(v)&&(B(v)==H(e.y)||B(v)==chord[e.y]))return true;
    return false;
}
template<class Basis>int replay(bool strong,bool fifo){
    Basis basis;
    vector<deque<State>> todo(m+1);
    long long seen=0,generated=0,processed=0;
    int lo=m+1,peak=0,mins=99;
    auto visit=[&](int x,int y,U bits){
        ++generated;
        if(x%2)swap(x,y);
        assert(x%2==0&&y%2==1&&side(x)!=side(y));
        State e{x,y,bits};
        if(success(e)){
            cout<<"SUCCESS at "<<generated<<" expanded "<<processed<<" kept "<<seen<<" mask "<<bits<<endl;
            exit(0);
        }
        if(!basis.add((x/2)*D+(y/2),bits))return;
        ++seen;
        int p=__builtin_popcount(bits);
        peak=max(peak,p);mins=min(mins,m-2-__builtin_popcount(bits&~U(leftAnti)));
        if(fifo)p=0;
        lo=min(lo,p);todo[p].push_back(e);
    };
    for(int z=0;z<D;++z){int i=(start+z)%D;visit(2*i,(2*i+2*r-3)%n,0);}
    while(true){
        while(lo<=m&&todo[lo].empty())++lo;
        if(lo>m)break;
        State e=todo[lo].front();todo[lo].pop_front();++processed;
        for(int first:{e.x,e.y}){
            int u=first,v=first==e.x?e.y:e.x;
            for(int a:{H(u),chord[u]}){
                if(a<0)continue;
                int b=mate(e,a);
                assert(b>=0&&mate(e,b)==a);
                bool add=a!=H(u);
                U plus=add?(1u<<index0[u]):0;
                if(b!=B(a)){
                    U minus=b==H(a)?0:(1u<<index0[a]);
                    visit(b,v,(e.bits|plus)&~minus);
                }else if(v==B(u)){
                    if(strong||!add)visit(b,a,e.bits);
                }else{
                    int t=B(v),w=mate(e,t);
                    assert(w>=0&&w!=v&&mate(e,w)==t);
                    U minus=w==H(t)?0:(1u<<index0[t]);
                    if(strong||!add||!minus)visit(b,w,(e.bits|plus)&~minus);
                }
            }
        }
    }
    assert(processed==seen);
    cout<<"NO generated "<<generated<<" expanded "<<processed<<" peak "<<peak<<" min absent "<<mins<<endl;
    return 0;
}
int main(int argc,char**argv){
    Z check=4;
    for(int j=0;j<59;++j)check=(mul(check,check)+P-2)%P;
    assert(check==0);
    if(argc<5)return 2;
    seed=atoi(argv[3]);spacing=atoi(argv[4]);start=argc>5?atoi(argv[5]):0;
    cout<<seed<<" "<<spacing<<" "<<start<<" ";
    init();bool strong=string(argv[2])=="enhanced",fifo=true;
    if(argc>1&&string(argv[1])=="Q")return replay<Rational>(strong,fifo);
    return replay<Quick>(strong,fifo);
}

