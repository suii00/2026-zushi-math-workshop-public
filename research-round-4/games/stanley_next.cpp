// Greedy S(0,4), zero-based. Mark exclusions only; count representations separately.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using Terms=std::vector<int>;
using Count=int64_t;
Count real_pairs(const Terms &a,int k) {
    Count count=0;
    for(int j=0;j<k;++j) {
        auto it=std::upper_bound(a.begin(),a.begin()+j,2*a[j]-a[k]);
        count+=a.begin()+j-it;
    }
    return count;
}
std::pair<Count,Count> coarse(const Terms &a,int k,int width) {
    Count low=0,high=0;
    for(int j=0;j<k;j+=width) for(int i=0;i<=j;i+=width) {
        Count size=i<j?(Count)width*width:(Count)width*(width-1)/2;
        if(2*a[j+width-1]-a[i]<a[k])low+=size;
        if(2*a[j]-a[i+width-1]<a[k])high+=size;
    }
    return {low,high};
}
int main(int argc, char** argv){
    int last=32768;
    if (argc == 2 && (std::string(argv[1]) == "--next-dyadic" || std::string(argv[1]) == "--terms")) last *= 2;
    else if (argc != 1) return 2;
    Terms a{0,4};std::vector<uint8_t> excluded(9);excluded[8]=1;
    for(int x=5;(int)a.size()<=last;++x) {
        if(x<(int)excluded.size() && excluded[x])continue;
        if((int)a.size()<last){
            if((int)excluded.size()<=2*x)excluded.resize(2*x+1);
            for(int old:a)excluded[2*x-old]=1;
        }
        a.push_back(x);
    }
    if (argc == 2 && std::string(argv[1]) == "--terms") {
        for (int term : a) std::cout << term << '\n';
        return 0;
    }
    std::cout<<"k a_k a_2k H_k H_2k P_k P_2k old_upper64 new_lower128\n";
    for(int k=16;2*k<=last;k*=2){
        int w=std::max(k/64,1);
        std::cout<<k<<' '<<a[k]<<' '<<a[2*k]<<' '<<a[k]-k-3<<' '<<a[2*k]-2*k-3<<' '
                 <<real_pairs(a,k)<<' '<<real_pairs(a,2*k)<<' '<<coarse(a,k,w).second<<' '<<coarse(a,2*k,w).first<<'\n';
    }
}
