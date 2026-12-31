#define main scorer_main
#include "ultra_check_123_search.cpp"
#undef main
#include <cassert>
struct Extreme {
    int minhit=10000000,idx=-1;
    P q;
    void take(int z,int t){
        if(z<minhit){minhit=z;idx=t;q=p;}
    }
    void report(const char*label){
        cout<<label<<" label "<<idx<<" ";
        show(minhit,q);
    }
};
Extreme present[2],absent[2];
void inspect(int regime){
    array<U,3> ok={};
    int total=0;
    for(int j=0;j*64<bits;++j){
        U a=~U(0),b=a;
        for(int i=0;i<n;++i){
            U t=cols[p[i]][j];
            U next=b^((a^b)&t);
            b=a&~t;a=next;
        }
        ok[j]=a|b;
        if((j+1)*64>bits)ok[j]&=(U(1)<<(bits%64))-1;
        total+=__builtin_popcountll(ok[j]);
    }
    assert(total);
    for(int t=0;t<n;++t){
        int cnt=0;
        for(int j=0;j*64<bits;++j)cnt+=__builtin_popcountll(ok[j]&cols[t][j]);
        present[regime].take(cnt,t);
        absent[regime].take(total-cnt,t);
    }
}
void visit(int i,U todo,int step){
    if(i==n){
        if(min(p[n-1],n-p[n-1])>=step)inspect(step>=2);
        return;
    }
    for(U s=todo;s;s&=s-1){
        int z=__builtin_ctzll(s);
        int d=abs(p[i-1]-z);
        if(min(d,n-d)<step)continue;
        if(i>2 && min(d,n-d)==step){
            int left=abs(p[i-2]-p[i-1]);
            if(min(left,n-left)<min(abs(p[2]-step),n-abs(p[2]-step)))continue;
        }
        if(i==n-1&&min(z,n-z)<min(abs(p[2]-step),n-abs(p[2]-step)))continue;
        p[i]=z;visit(i+1,todo^(U(1)<<z),step);
    }
}
int main(){
    for(auto N:{7,13}){
        init(N,(N+2)/3);
        assert(bits<=192);
        for(int i=0;i<2;++i){present[i]=Extreme{};absent[i]=Extreme{};}
        for(int t=N/2;t>=1;--t){
            p[0]=0;p[1]=t;
            visit(2,((U(1)<<n)-1)^1^(U(1)<<t),t);
        }
        for(int i=0;i<2;++i){
            cout<<(i?"no common edge":"some common edge")<<endl;
            present[i].report("keep");
            absent[i].report("avoid");
        }
    }
}

