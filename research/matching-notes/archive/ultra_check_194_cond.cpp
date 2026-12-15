// Reproduce the 14-item instance. The all-direction argument does not use randomness.
#include <algorithm>
#include <bitset>
#include <cstdio>
#include <random>
using namespace std;

constexpr int n = 14, hi = 285, lo = 36;
int d[n];
using Spectrum = bitset<n*hi+1>;

Spectrum reachable(int omit) {
    Spectrum p(1);
    for (int i=0; i<n; ++i)
        if (i!=omit) p |= p << d[i];
    return p;
}

int main() {
    mt19937_64 gen(194);
    for (int trial=0; trial<11000000; ++trial) {
        int total=0;
        for (int i=0; i<n-1; ++i) {
            int z;
            do { z = lo + gen() % (hi-lo+1); }
            while (find(d,d+i,z) != d+i);
            d[i]=z;
            total+=z;
        }
        // Make h the missing weight in the first n-1 items. Its complement
        // r=total-h also stays missing if the last item is r-h.
        auto p=reachable(n-1);
        for (int h=(total-hi+1)/2; 2*h<=total-lo; ++h) {
            int r=total-h;
            d[n-1]=r-h;
            if (p[h] || h<d[n-1] || !p[h-d[n-1]]) continue;
            bool ok=true;
            for (int i=0; i<n-1 && ok; ++i)
                ok = h>=d[i] && p[h-d[i]] && p[h+d[i]];
            if (!ok || 2*(*max_element(d,d+n))>=r) continue;
            for (int i=0; i<n-1 && ok; ++i) {
                auto q=reachable(i);
                for (int j=0; j<n; ++j)
                    if (i!=j && (!q[r+d[j]] || !q[r-d[j]])) {ok=false;break;}
            }
            if (ok) {
                sort(d,d+n);
                printf("trial=%d r=%d\n",trial,r);
                for (int z:d) printf("%d ",z);
                puts("");
                return 0;
            }
        }
    }
    return 1;
}

