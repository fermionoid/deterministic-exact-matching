#define main probe_main
#include "ultra_check_04_probe.cpp"
#undef main
int main(int argc,char**argv){
    int reps=argc>1?atoi(argv[1]):100000;
    int line[5][5],label=0;
    for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)line[i][j]=line[j][i]=label++;
    int survive=0,saved=0;
    for(int run=0;run<reps;run++){
        init(20);
        for(int i=0;i<10;i++)edge(2*i,2*i+1,0);
        for(int i=0;i<5;i++){
            vector<int> a;
            for(int j=0;j<5;j++)if(i!=j)a.push_back(2*line[i][j]+(i>j?R(2):0));
            shuffle(a.begin(),a.end(),rng);
            for(int j=0;j<4;j++)edge(a[j],a[(j+1)%4]^1,-1);
        }
        pms.clear();enumerate(all,0,0);
        for(int mode=0;mode<9;mode++) {
            if(mode) {
                for(int i=0;i<5;i++){
                    int h=10+4*i;
                    int c=-(mode%3==0?1:1+R(15));
                    for(int j=h;j<h+3;j++){
                        w[j]=R(41)-20;
                        c-=w[j];
                    }
                    w[h+3]=c;
                }
            }
            U basis[64]={},y=1023;
            bool fail=false;
            PM minpm{0,y};
            for(auto pm:pms) {
                if(pm.m==y)continue;
                if(mode) {
                    U t=pm.m;pm.c=0;
                    while(t)pm.c+=w[pop(t)];
                    if(pm.c>=0)continue;
                }
                if(pm<minpm)minpm=pm;
                U z=(pm.m^y)|(1ULL<<63);
                while(z) {
                    int j=__builtin_ctzll(z);
                    if(j==63){fail=true;break;}
                    if(!basis[j]){basis[j]=z;break;}
                    z^=basis[j];
                }
                if(fail)break;
            }
            if(!fail){
                ++survive;
                ++epoch;
                if(!rebuilt(minpm.m,y)){
                   printf("FOUND lines run=%d mode=%d survivor=%d x=%llu y=%llu\n",run,mode,survive,(unsigned long long)minpm.m,(unsigned long long)y);
                   for(int i=0;i<m;i++)printf("(%d,%d,%d),",u[i],v[i],w[i]);
                   puts("");fflush(stdout);return 0;
                }
            }
        }
        if((run+1)%20000==0){printf("runs=%d survivors=%d\n",run+1,survive);fflush(stdout);}
    }
}
