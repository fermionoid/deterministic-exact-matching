// Exhaust no-hit prefixes; include only the independent enumeration in this round.
#define main scorer_main
#include "ultra_check_123_search.cpp"
#undef main
#include <cassert>
template<int W> struct Checker{
    using Set=array<U,W>;
    Set ext[64];
    vector<Set> covered;
    long long seen[64]={};
    bool extend(int step,int i,U todo,const Set& a,const Set& b){
        // a and b refer to the allowed parity of the next chosen B-position.
        ++seen[i];
        assert(i<n);
        for(U x=todo;x;x&=x-1){
            int z=__builtin_ctzll(x);
            int d=abs(p[i-1]-z);
            if(min(d,n-d)<step)continue;
            if(i==1&&z!=step)continue;
            if(i==n-1&&min(z,n-z)<step)continue;
            // Use only a shortest arc as 0->step.
            // If another step-length arc touches a smaller distance to
            // a neighbour, rotate to a preferred occurrence.
            if(i>2 && d!=0 && min(d,n-d)==step){
                int left=abs(p[i-2]-p[i-1]);
                if(min(left,n-left)<min(abs(p[2]-step),n-abs(p[2]-step)))continue;
            }
            if(i==n-1){
                int tail=min(z,n-z),head=min(abs(p[2]-step),n-abs(p[2]-step));
                if(tail<head)continue;
            }
            U rem=todo^(U(1)<<z);
            Set c,e;
            bool forced=false;
            for(int j=0;j<W;++j){
                U t=ext[z][j];
                c[j]=b[j]^((a[j]^b[j])&t);
                e[j]=a[j]&~t;
                if(i>=k-1 && ((c[j]|e[j])&covered[rem][j])){
                    forced=true;break;
                }
            }
            if(forced)continue;
            p[i]=z;
            if(i==n-1){
                assert(score(p)==0);show(0,p);return true;
            }
            if(extend(step,i+1,rem,c,e))return true;
        }
        return false;
    }
    void run(){
        assert(n<=19 && bits<=W*64);
        covered.resize(1<<n);
        for(int i=0;i<n;++i)
          for(int j=0;j<W;++j)ext[i][j]=(j*64<bits?cols[i][j]:0);
        for(int i=0;i<bits;++i)covered[0][i/64]|=U(1)<<(i%64);
        for(int s=1;s<(1<<n);++s){
            int x=__builtin_ctz(s);
            for(int j=0;j<W;++j)covered[s][j]=covered[s^(1<<x)][j]&~ext[x][j];
        }
        p[0]=0;
        Set first=covered[0],second=covered[0];
        for(int j=0;j<W;++j)second[j]&=~ext[0][j];
        for(int t=n/2;t;--t){
            if(extend(t,1,(U(1)<<n)-2,first,second))return;
        }
        cout<<n<<" "<<k<<" no counterexample. active prefix counts:";
        for(int i=1;i<n;++i)cout<<" "<<seen[i];
        cout<<endl;
    }
};
int main(int argc,char**argv){
    init(atoi(argv[1]),atoi(argv[2]));
    if(bits<=6*64)Checker<6>().run();
    else if(bits<=12*64)Checker<12>().run();
    else if(bits<=20*64)Checker<20>().run();
    else Checker<40>().run();
}

