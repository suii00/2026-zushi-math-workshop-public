// A trial list of seams. The full return map, not this input, proves the cycle.
#pragma once
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

namespace {
struct Entry {
    int phase, height, index;
};
std::vector<Entry> toggles;

// Input one row per height: height, support in hex, then one hex mask per
// supported position in increasing order. Bit 0 is always the reference phase.
void load_seeds(int begin,int end,int period){
    assert(period>1 && period<=copies && copies%period==0);
    std::size_t positions=0;
    for(int b=begin;b<end;++b){
        int line=0;
        std::string support;
        std::cin>>std::dec>>line>>support;
        assert(std::cin && line==b && !support.empty());
        assert(int(support.size())<=(b+3)/4);
        int i=0;
        for(auto it=support.rbegin();it!=support.rend();++it){
            char c=*it;
            assert(('0'<=c && c<='9')||('a'<=c && c<='f'));
            int nibble=c>='a'?c-'a'+10:c-'0';
            for(int bit=0;bit<4;++bit,++i)if((nibble>>bit)&1){
                assert(i<b);
                std::uint64_t mask=0;
                std::cin>>std::hex>>mask;
                assert(std::cin && mask && !(mask&1));
                assert(period==64 || !(mask>>period));
                for(int j=1;j<copies;++j)
                    if((mask>>(j%period))&1)toggles.push_back({j,b,i});
                ++positions;
            }
        }
    }
    std::cout<<"heights "<<begin<<".."<<end-1<<" period "<<period
             <<" support "<<positions<<" toggles "<<toggles.size()<<"\n";
}
} // namespace
