// Exact representation counts for every k, using a monotone first admissible i.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
using Int = std::int64_t;
struct Ratio {
    Int n, d;
    bool operator<(const Ratio& r) const { return (__int128)n*r.d < (__int128)r.n*d; }
};
int main(int argc,char** argv) {
    if(argc!=2) return 2;
    std::ifstream file(argv[1]); std::vector<int> a; int v;
    while(file>>v) a.push_back(v);
    if(a.size()!=65537 || a.back()!=118015337 || !std::is_sorted(a.begin(),a.end()))return 2;
    std::vector<Int> pairs(a.size());
    for(int k=16;k<(int)a.size();++k) {
        int i=0;
        for(int j=0;j<k;++j) {
            while(2*a[j]-a[i]>=a[k])++i;
            pairs[k]+=j-i;
        }
    }
    Ratio lowest{1,1}, zero{0,1}, target{607,9990};
    int arg=0, neg=0,weak=0;
    for(int k=16;2*k<(int)a.size();++k) {
        Int h=a[k]-k-3,hh=a[2*k]-2*k-3;
        Ratio r{pairs[2*k]*h-pairs[k]*hh,h*hh};
        if(r<lowest){lowest=r; arg=k;}
        if(r<zero)++neg;
        if(r<target)++weak;
    }
    Int g=std::gcd(lowest.n,lowest.d);
    std::cout<<"k=16..32768 tested=32753 negative="<<neg<<" below607/9990="<<weak
             <<" minimum_at="<<arg<<" minimum="<<lowest.n/g<<"/"<<lowest.d/g<<"\n";
    for(int k=16;k<=32768;k*=2)std::cout<<k<<" "<<pairs[k]<<" "<<pairs[2*k]<<"\n";
}
