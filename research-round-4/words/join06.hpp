#pragma once
#include <algorithm>
#include <cstdint>
#include <string>
#include <vector>

using Count = std::int64_t;
struct Piece {
    std::string word;
    std::vector<Count> prefix;
    explicit Piece(const std::string& value) : word(value), prefix(value.size()+1) {
        for (std::size_t i=0; i<value.size(); ++i) {
            // Each coordinate in a half is < 2^24. Equality of sums is exact.
            Count unit=value[i]=='a' ? 1 : value[i]=='b' ? (Count{1}<<24) : 0;
            prefix[i+1]=prefix[i]+unit;
        }
    }
};

struct Witness { int half, start; };

inline Witness first_bad(const Piece& left, const Piece& right, int i, int j,
                         int minimum_half=2, int maximum_half=1000000000) {
    const int size=i+static_cast<int>(right.word.size())-j;
    const Count delta=left.prefix[i]-right.prefix[j];
    auto prefix=[&](int t) {return t<=i ? left.prefix[t] : right.prefix[t-i+j]+delta;};
    for (int h=minimum_half; h<=std::min(maximum_half,size/2); ++h) {
        int first=std::max(0,i-2*h+1), last=std::min(i-1,size-2*h);
        for (int start=first; start<=last; ++start) {
            if (prefix(start)+prefix(start+2*h)==2*prefix(start+h)) return {h,start};
        }
    }
    return {0,0};
}
