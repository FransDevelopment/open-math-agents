// Enclose theta(N) by weighted Eratosthenes sieving on the distinct floor quotients.
// MPFR supplies directed bounds only for the initial logarithms and log-factorials.
// Every subsequent operation on the intervals is exact fixed-point integer arithmetic.
#include <mpfr.h>
#include <cstdint>
#include <cmath>
#include <iostream>
#include <string>
#include <vector>
#include <stdexcept>
#include <algorithm>
using U = std::uint64_t;
using I = __int128_t;
constexpr int bits = 42;
struct Bounds { I lo, hi; };
Bounds minus_b(Bounds a, Bounds b) { return {a.lo-b.hi,a.hi-b.lo}; }
struct Mpfr {
    mpfr_t a, value;
    Mpfr() { mpfr_init2(a,192); mpfr_init2(value,192); }
    ~Mpfr() { mpfr_clear(value); mpfr_clear(a); }
    I fixed(mpfr_rnd_t dir) {
        // Extract a small high word plus the remaining scaled low word without double conversion.
        auto whole=mpfr_get_ui(value,MPFR_RNDD);
        mpfr_sub_ui(value,value,whole,dir);
        mpfr_mul_2ui(value,value,bits,dir);
        return (I(whole)<<bits) + mpfr_get_ui(value,dir);
    }
    Bounds logs(U n,bool factorial) {
        int (*f)(mpfr_ptr,mpfr_srcptr,mpfr_rnd_t)=factorial?mpfr_lngamma:mpfr_log;
        mpfr_set_ui(a,n+(factorial?1:0),MPFR_RNDN);
        f(value,a,MPFR_RNDD); auto lo=fixed(MPFR_RNDD);
        f(value,a,MPFR_RNDU); return {lo,fixed(MPFR_RNDU)};
    }
};
std::string digits(I n) {
    if (n<0) return "-"+digits(-n);
    std::string s;
    do { s+=char('0'+n%10); n/=10; } while(n);
    std::reverse(s.begin(),s.end()); return s;
}
int main(int argc,char**argv) {
    if(argc!=2) return 2;
    U N=std::stoull(argv[1]); if(N<2 || N>10000000000ULL) return 2;
    U r=std::sqrt((long double)N);
    while ((r+1)*(r+1)<=N) ++r;
    while (r*r>N) --r;
    std::vector<U> vs;
    for(U i=1;i<=N;) { U v=N/i; vs.push_back(v); i=N/v+1; }
    auto index=[&](U v)->size_t { return v<=r?vs.size()-v:N/v-1; };
    std::vector<Bounds> wt; std::vector<U> ct; Mpfr mp;
    for(auto v:vs) { wt.push_back(mp.logs(v,true)); ct.push_back(v-1); }
    for(U p=2;p<=r;++p) {
        auto prev=index(p-1);
        if(ct[index(p)]==ct[prev]) continue;
        auto lp=mp.logs(p,false);
        for(size_t i=0;i<vs.size() && vs[i]>=p*p;++i) {
            size_t j=index(vs[i]/p);
            // Surviving multipliers >=p give the composites with least prime factor p.
            U k=ct[j]-ct[prev];
            Bounds removed=minus_b(wt[j],wt[prev]);
            removed.lo+=k*lp.lo; removed.hi+=k*lp.hi;
            wt[i]=minus_b(wt[i],removed);
            ct[i]-=k;
        }
    }
    if(wt[0].lo>wt[0].hi) throw std::logic_error("reversed interval");
    std::cout << N << " " << ct[0] << " " << digits(wt[0].lo) << " "
              << digits(wt[0].hi) << " " << (1ULL<<bits) << "\n";
}
