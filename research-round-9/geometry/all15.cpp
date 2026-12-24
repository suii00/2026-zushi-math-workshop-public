// Check all five-subsets of the rational candidates against the old lines.
// The order of inequalities is optimized once by sorting by old imbalance.
#include <algorithm>
#include <array>
#include <cmath>
#include <iostream>
#include <numeric>
#include <vector>

int main() {
    int n,m;
    if (!(std::cin>>n>>m) || n!=76 || m!=153) return 1;
    std::vector<int> old(m);
    std::vector<std::vector<int>> sign(m,std::vector<int>(n));
    for(int i=0;i<m;++i) {
        std::cin>>old[i];
        for(int &x : sign[i]) if (!(std::cin>>x) || std::abs(x)>1) return 2;
    }
    std::vector<int> order(m);
    std::iota(order.begin(),order.end(),0);
    std::stable_sort(order.begin(),order.end(),[&](int i,int j){return std::abs(old[i])<std::abs(old[j]);});
    unsigned long long total=0,remaining=0;
    for(int a=0;a<n;++a) for(int b=a+1;b<n;++b) for(int c=b+1;c<n;++c)
    for(int d=c+1;d<n;++d) for(int e=d+1;e<n;++e) {
        ++total;
        bool passes=true;
        for(int i:order) {
            const auto &r=sign[i];
            if(std::abs(old[i]+r[a]+r[b]+r[c]+r[d]+r[e])<=2) {passes=false;break;}
        }
        if(passes) {
            ++remaining;
            std::cout<<a<<' '<<b<<' '<<c<<' '<<d<<' '<<e<<'\n';
        }
    }
    std::cerr<<"five-subsets "<<total<<" satisfy all old lines "<<remaining<<'\n';
}
