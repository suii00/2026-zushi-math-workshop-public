#pragma once
#include <algorithm>
#include <bit>
#include <cstdint>
#include <stdexcept>
#include <vector>

class LegalTable {
    unsigned side;
    std::vector<uint16_t> completion;
public:
    explicit LegalTable(unsigned n) : side(n), completion(size_t(n)*n) {
        unsigned words=(2*n+63)/64;
        std::vector<uint64_t> occupied(size_t(n)*words);
        auto set_pair=[&](unsigned x,unsigned y,unsigned partner) {
            // The same pair can occur twice in one triple with equal coordinates.
            occupied[size_t(x)*words+y/64] |= uint64_t(1)<<(y%64);
            if(y<n) completion[size_t(x)*n+y]=partner;
        };
        for(unsigned a=0;a<n;++a) for(unsigned b=a;b<n;++b) {
            auto first=occupied.data()+size_t(a)*words, second=occupied.data()+size_t(b)*words;
            if((first[b/64]>>(b%64)) & 1) continue;
            // Every c<b has been settled by the lexicographically earlier
            // sorted triple (a,b,c). Seek the first eligible c>=b.
            auto j=b/64;
            for (;j<words;++j) {
                uint64_t available=~(first[j]|second[j]);
                if(j==b/64) available &= ~uint64_t(0)<<(b%64);
                unsigned forbidden=a^b;
                if((a||b) && j==forbidden/64) available &= ~(uint64_t(1)<<(forbidden%64));
                if(!available) continue;
                unsigned c=64*j+std::countr_zero(available);
                if(c>=2*n) throw std::runtime_error("missing bounded completion");
                set_pair(a,b,c); set_pair(a,c,b); set_pair(b,c,a);
                break;
            }
            if(j==words) throw std::runtime_error("no uncovered partner found");
        }
    }
    unsigned get(unsigned x,unsigned y) const {
        if(y<x) std::swap(x,y);
        if(y>=side) throw std::runtime_error("missing two small coordinates");
        return completion[size_t(x)*side+y];
    }
};
