// Recompute every sign from homogeneous coordinates. Check every surviving old-line tuple.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
using P = std::array<long long,3>;

int orientation(const P& a,const P& b,const P& c) {
    using I=__int128;
    I det=I(a[0])*(I(b[1])*c[2]-I(b[2])*c[1])
         -I(a[1])*(I(b[0])*c[2]-I(b[2])*c[0])
         +I(a[2])*(I(b[0])*c[1]-I(b[1])*c[0]);
    return (det>0)-(det<0);
}
int main(){
    constexpr int n=97;
    std::array<P,n> pts;
    for(auto &p:pts) {
        for(auto &v:p) if(!(std::cin>>v) || std::abs(v)>1000000000) return 1;
        if(p[2]<=0) return 1;
    }
    static int8_t signs[n][n][n];
    for(int a=0;a<n;++a) for(int b=a+1;b<n;++b)
        for(int c=0;c<n;++c) signs[a][b][c]=orientation(pts[a],pts[b],pts[c]);
    std::array<int,26> ids;
    for(int i=0;i<21;++i) ids[i]=i;
    unsigned count=0, survivors=0;
    std::array<int,4> tally{};
    while(std::cin>>ids[21]>>ids[22]>>ids[23]>>ids[24]>>ids[25]){
        for(int i=21;i<26;++i) ids[i]+=21;
        if(!std::is_sorted(ids.begin(),ids.end())||ids[25]>=n||std::adjacent_find(ids.begin(),ids.end())!=ids.end()) return 2;
        ++count;
        int best=26;
        for(int i=0;i<26 && best>0;++i) for(int j=i+1;j<26;++j){
            int d=0;
            for(int k:ids) d+=signs[ids[i]][ids[j]][k];
            best=std::min(best,std::abs(d));
        }
        ++tally[std::min(best,3)];
        if(best>=3) ++survivors;
    }
    std::cout<<"full 26-point determinant checks "<<count<<" hist 0,1,2,>=3:";
    for(auto x:tally)std::cout<<' '<<x;
    std::cout<<'\n';
    return (count!=18213||survivors!=0);
}
